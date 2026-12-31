module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.RunRadioPt

/-!
# Final fan: Amplitude operations and support

Part of ADS demit.
* Wax: Bearing surface
* Track: Primitives on straight tracks
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
# Wax: Bearing surface

We work with amplitudes as functions in `Air` **after**
primary stripping but generally **before** secondary stripping.
The regularity preserved through all-defect iterations will
of course be full box width **after both** strippings.

This part handles pointwise operations. In particular we use lifts
jointly over clauses, and full-width regularity clause by clause.
Aperture control lets us use any lift of a multiplier agreeing where
our input could be nonzero; e.g., we can clip geometry reads in the
Lift proofs.

Also some slice/secular identities for the tables.

-/

section

open ZoomCalc T.Glide E.Place
open scoped Matrix

open Pin Pane

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)

/-! ## Stamps -/

section minimal
variable {A R : Type}

def waxOff (c : p.S.Clause) [SMul KC A] (f : Air → A) : Air → A :=
  fun w => KC.wave (-p.hissPhase c w) • f w

/-- Clausewise regularity (needs no lifts). -/
structure Wax (c : p.S.Clause) [Zero A] [SMul KC A] [Arcs A] (f : Air → A) : Prop where
  dark {w} : ¬p.OnAir c w → f w = 0
  refrain {t v} : p.refrain t v → ∀ w, f (w + ![t, v, 0, 0, 0, 0]) = f w
  period : p.role c = .old → ∀ w, ∀ {i}, IntK i → f (w + Pi.single 3 i) = f w
  on {w} : p.OnAir c w → Hol (p.waxOff c f) (box p.humid w)

/-- Joint, with lifts. -/
structure DiscWax [Zero A] [SMul KC A] [Arcs A] [Reps A R] (F : p.S.Clause → Air → A) : Prop where
  wax (c) : p.Wax c (F c)
  lifts : Lifts (Function.uncurry F)

variable {p} {c : p.S.Clause} [Arcs A] {f : Air → A} {F : p.S.Clause → Air → A}

section
variable [Zero A] [SMul KC A]

theorem Wax.support (s : p.Wax c f) {w} (h : f w ≠ 0) : p.OnAir c w :=
  by_contra fun e => h (s.dark e)

theorem Wax.hush (s : p.Wax c f) (h : p.OK) {w} (e : ¬p.OnAir c w) :
    Set.EqOn f 0 (box p.humid w) := fun _ hu => s.dark fun hu' =>
  e (h.onAir_move hu' ((box_eq hu).symm ▸ mem_box_self))

theorem DiscWax.lift [Reps A R] (s : p.DiscWax F) (c) : Lifts (F c) :=
  ((LiftsOn.const c).pair .id).post s.lifts

end

variable [AddCommGroup A] [Module KC A]

theorem Wax.hol (s : p.Wax c f) (h : p.OK) (w) : Hol (p.waxOff c f) (box p.humid w) := by
  by_cases e : p.OnAir c w
  · exact s.on e
  · refine (Hol.const 0).congr (fun u hu => ?_)
    rw [waxOff, s.hush h e hu, Pi.zero_apply, smul_zero]

theorem Wax.zero : p.Wax c (0 : Air → A) where
  dark _ := rfl
  refrain _ _ := rfl
  period _ _ _ _ := rfl
  on _ := (Hol.const 0).congr fun _ _ => (smul_zero _).symm

theorem DiscWax.zero [Reps A R] : p.DiscWax (0 : p.S.Clause → Air → A) := ⟨fun _ => .zero, .const _⟩

variable [Module K A] [Prices A] [Cart A] {g : Air → A} {G : p.S.Clause → Air → A}

theorem Wax.sub (s : p.Wax c f) (t : p.Wax c g) : p.Wax c (f-g) where
  dark e := by simp [s.dark e, t.dark e]
  refrain h w := congrArg₂ (· - ·) (s.refrain h w) (t.refrain h w)
  period h w _ i := congrArg₂ (· - ·) (s.period h w i) (t.period h w i)
  on e := ((s.on e).sub (t.on e)).congr fun _ _ => (smul_sub ..).symm

theorem DiscWax.sub [Reps A R] [AddCommGroup R] [RepsGroup A R]
    (s : p.DiscWax F) (t : p.DiscWax G) : p.DiscWax (F-G) :=
  ⟨fun c => (s.wax c).sub (t.wax c), s.lifts.sub t.lifts⟩

theorem Wax.add (s : p.Wax c f) (t : p.Wax c g) : p.Wax c (f+g) := by
  simpa using s.sub (Wax.zero.sub t)

theorem DiscWax.add [Reps A R] [AddCommGroup R] [RepsGroup A R]
    (s : p.DiscWax F) (t : p.DiscWax G) : p.DiscWax (F+G) := by
  simpa using s.sub (DiscWax.zero.sub t)

variable [IsScalarTower K KC A] [SMulCommClass K KC A]

theorem Wax.airy [ElemTheory] (s : p.Wax c f) (h : p.OK) (w) : Hol f (box p.airy w) :=
  h.devent (s.hol h w) fun _ => s.support

theorem Wax.smul (s : p.Wax c f) (k : KC) : p.Wax c (k • f) where
  dark e := by simp [s.dark e]
  refrain h w := congrArg (k • ·) (s.refrain h w)
  period h w _ i := congrArg (k • ·) (s.period h w i)
  on e := ((Hol.const k).smul' (s.on e)).congr fun _ _ => smul_comm ..

end minimal

def render (c : p.S.Clause) (l : Stereo) : Surface :=
  fun w => (p.needle c w).render (l w)

variable {p} {F : p.Amp} {c : p.S.Clause} {f : Surface} {l : Stereo}

theorem Packed.wax (s : p.Packed F) (c) : p.Wax c (F c) where
  dark e := by_contra fun k => e (s.support _ _ k)
  refrain h := s.refrain h c
  period h := s.period (played_old h)
  on _ := s.hol _ _

theorem Packed.discWax (s : p.Packed F) : p.DiscWax F := ⟨s.wax, s.lifts⟩

theorem DiscWax.pack (s : p.DiscWax F) (h : p.OK) (trim : ∀ c, p.trimmed c (F c))
    (b : ∃ q, Price q F) : p.Packed F where
  lifts := s.lifts
  bounded := b
  symm c w := (trim c w).1
  support c _ := (s.wax c).support
  refrain h c := (s.wax c).refrain h
  period e := (s.wax _).period (play_old e)
  hol c := (s.wax c).hol h

/-! ## The aperture clip -/

abbrev halo (p : SetUp) : K := p.S.ε⁻¹

namespace OK

variable (h : p.OK)
include h

theorem bounded_at {w} (e : p.OnAir c w) : |w 4| ≤ p.halo ∧ |w 5| ≤ p.halo := by
  have b := h.band (h.site_core e).shelf
  have m := h.ready.ruling.bounded b (h.reader b (h.site_at e))
  rwa [(h.geometry c).left e.1] at m

theorem halo_pos : 0 < p.halo := inv_pos.mpr h.ready.stage.chart.pos

theorem halo_exact : ExactPrice 0 p.halo := neg_zero (G := ℝ) ▸ h.ready.stage.chart.exact.inv

end OK

variable (p)

def haloHold (x : K) := max (-(p.halo+p.halo)) (min (p.halo+p.halo) x)

def haloStub (w : Air) : K4 := ![0, 0, p.haloHold (w 4), p.haloHold (w 5)]

theorem hold_self {x} (g : |x| ≤ p.halo+p.halo) : p.haloHold x = x := by
  rw [haloHold, min_eq_right (abs_le.mp g).2, max_eq_right (abs_le.mp g).1]

theorem halo_self {w} (x : |w 4| ≤ p.halo+p.halo) (y : |w 5| ≤ p.halo+p.halo) :
    p.haloStub w = stub w := by rw [haloStub, p.hold_self x, p.hold_self y, stub]

theorem lift_hold : Lifts p.haloHold :=
  (LiftsOn.const _).max ((LiftsOn.const _).min .id)

theorem lift_halo : Lifts p.haloStub := by
  have e : Lifts (fun w : Air => w) := .id
  apply LiftsOn.pi; intro i; fin_cases i
  · exact .const _
  · exact .const _
  · exact (e.apply 4).post p.lift_hold
  · exact (e.apply 5).post p.lift_hold

variable {p}

namespace OK

variable (h : p.OK)
include h

theorem price_hold (x) : Price 0 (p.haloHold x) := by
  have g := h.halo_exact.price
  refine (g.add g).of_abs_le (le_trans (abs_le.mpr ⟨le_max_left .., ?_⟩) (le_abs_self _))
  exact max_le (neg_le_self (add_nonneg h.halo_pos.le h.halo_pos.le)) (min_le_left ..)

theorem halo_patch (w) : p.haloStub w ∈ Glass.patch :=
  ⟨h.price_hold _, h.price_hold _⟩

theorem held {w} (e : p.OnAir c w) : p.haloStub w = stub w :=
  have u := h.bounded_at e
  have d := le_add_of_nonneg_right (a := p.halo) h.halo_pos.le
  p.halo_self (u.1.trans d) (u.2.trans d)

end OK

/-! ## Pointwise flag calculus -/

abbrev refrainAir (t v : K) : Air := ![t, v, 0, 0, 0, 0]

theorem needle_turn (w) (t v) :
    p.needle c (w + refrainAir t v) = p.needle c w := by
  have e : stub (w + refrainAir t v) = stub w := by
    unfold stub
    rw [Pi.add_apply, Pi.add_apply]
    simp [refrainAir]
  rw [needle, needle, e]

theorem needle_add (w) (t : K) :
    p.needle c (w + Pi.single 3 t) = p.needle c w := by
  have e : stub (w + Pi.single 3 t) = stub w := by simp [stub]
  rw [needle, needle, e]

theorem needle_sec (w) : (p.needle c w).sec = p.sec c := rfl

section
variable [Factory]

namespace Dressed

variable (h : p.Dressed)
include h

theorem needle_clear {w} (e : p.OnAir c w) : (p.needle c w).Clear (p.speedLog c) :=
  h.clear c e.1

variable {A B R T : Type} [AddCommGroup A] [AddCommGroup B] [Module KC A] [Module KC B]
  [Arcs A] (op : Flag → A → B)

theorem wax_needle [ArcTheory] [Arcs B] (lin : ∀ n, IsLinearMap KC (op n))
    (act : ∀ {N}, Flag.Path N → ∀ {Y}, Arc Y → Arc (fun i => op (N i) (Y i)))
    {f} (s : p.Wax c f) : p.Wax c (fun w => op (p.needle c w) (f w)) where
  dark e := by rw [s.dark e, (lin _).map_zero]
  refrain hv w := by rw [s.refrain hv, needle_turn]
  period hv w _ hi := by rw [s.period hv _ hi, needle_add]
  on hw := by
    intro γ hg maps
    have a : Flag.Path (fun i => p.needle c (γ i)) :=
      h.path c (stub_hol hg maps) fun _ hi => (h.onAir_move hw (maps hi)).1
    exact (act a (s.on hw hg maps)).congr fun _ _ => (lin _).map_smul ..

theorem lift_needle [Reps A R] [Reps B T] (lin : ∀ n, IsLinearMap KC (op n))
    (act : ∀ {N : p.S.Clause × Air → Flag}, Flag.Liftable N Set.univ →
      ∀ {Y}, Lifts Y → Lifts (fun i => op (N i) (Y i))) {F} (s : p.DiscWax F) :
    Lifts (fun i : p.S.Clause × Air => op (p.needle i.1 i.2) (F i.1 i.2)) := by
  have g := h.lift_spindle (LiftsOn.id (U := (Set.univ : Set (p.S.Clause × Air)))).fst
    (LiftsOn.id.snd.post p.lift_halo) (fun _ _ => h.halo_patch _)
  apply (act g s.lifts).congr
  intro i _
  dsimp only [needle, Function.uncurry]
  by_cases e : p.OnAir i.1 i.2
  · rw [h.held e]
  · rw [(s.wax _).dark e, (lin _).map_zero, (lin _).map_zero]

theorem price_needle [Prices A] [Prices B] [PriceGroup B] {q d}
    (lin : ∀ n, IsLinearMap KC (op n))
    (act : ∀ {n : Flag}, n.Clear (p.speedLog c) → ∀ {y}, Price q y → Price d (op n y))
    {f} (s : p.Wax c f) (g : Price q f) :
    Price d (fun w => op (p.needle c w) (f w)) := by
  intro w
  dsimp only
  by_cases e : p.OnAir c w
  · exact act (h.needle_clear e) (g w)
  · rw [s.dark e, (lin _).map_zero]; exact .zero

end Dressed

variable {L : p.S.Clause → Stereo} {q : ℝ}

theorem Wax.tt [ArcTheory] (s : p.Wax c f) (h : p.Dressed) : p.Wax c (p.tt c f) :=
  h.wax_needle _ Flag.lin_label Flag.Path.label s

theorem DiscWax.tt [ArcTheory] (s : p.DiscWax F) (h : p.Dressed) :
    p.DiscWax (fun c => p.tt c (F c)) :=
  ⟨fun c => (s.wax c).tt h, h.lift_needle _ Flag.lin_label Flag.Liftable.label s⟩

theorem Wax.price_tt (s : p.Wax c f) (h : p.Dressed) (g : Price q f) :
    Price q (p.tt c f) :=
  h.price_needle _ Flag.lin_label Flag.Clear.price_label s g

theorem Wax.lead [ArcTheory] (s : p.Wax c f) (h : p.Dressed) : p.Wax c (p.lead c f) :=
  h.wax_needle _ Flag.lin_lead Flag.Path.lead s

theorem DiscWax.lead [ArcTheory] (s : p.DiscWax F) (h : p.Dressed) :
    p.DiscWax (fun c => p.lead c (F c)) :=
  ⟨fun c => (s.wax c).lead h, h.lift_needle _ Flag.lin_lead Flag.Liftable.lead s⟩

theorem Wax.price_lead (s : p.Wax c f) (h : p.Dressed) (g : Price q f) :
    Price (2*p.speedLog c + q) (p.lead c f) :=
  h.price_needle _ Flag.lin_lead Flag.Clear.price_lead s g

theorem Wax.rest [ArcTheory] (s : p.Wax c f) (h : p.Dressed) : p.Wax c (p.rest c f) :=
  h.wax_needle _ Flag.lin_rest Flag.Path.rest s

theorem DiscWax.rest [ArcTheory] (s : p.DiscWax F) (h : p.Dressed) :
    p.DiscWax (fun c => p.rest c (F c)) :=
  ⟨fun c => (s.wax c).rest h, h.lift_needle _ Flag.lin_rest Flag.Liftable.rest s⟩

theorem Wax.price_rest (s : p.Wax c f) (h : p.Dressed) (g : Price q f) :
    Price q (p.rest c f) :=
  h.price_needle _ Flag.lin_rest Flag.Clear.price_rest s g

theorem Wax.make [ArcTheory] (s : p.Wax c f) (h : p.Dressed) : p.Wax c (p.make c f) :=
  h.wax_needle _ Flag.lin_make Flag.Path.make s

theorem DiscWax.make [ArcTheory] (s : p.DiscWax F) (h : p.Dressed) :
    p.DiscWax (fun c => p.make c (F c)) :=
  ⟨fun c => (s.wax c).make h, h.lift_needle _ Flag.lin_make Flag.Liftable.make s⟩

theorem Wax.price_make (s : p.Wax c f) (h : p.Dressed) (g : Price q f) :
    Price (p.speedLog c + q) (p.make c f) :=
  h.price_needle _ Flag.lin_make Flag.Clear.price_make s g

theorem Wax.render [ArcTheory] (s : p.Wax c l) (h : p.Dressed) : p.Wax c (p.render c l) :=
  h.wax_needle _ Flag.lin_render Flag.Path.render s

theorem DiscWax.render [ArcTheory] (s : p.DiscWax L) (h : p.Dressed) :
    p.DiscWax (fun c => p.render c (L c)) :=
  ⟨fun c => (s.wax c).render h, h.lift_needle _ Flag.lin_render Flag.Liftable.render s⟩

theorem Wax.price_render (s : p.Wax c l) (h : p.Dressed) (g : Price q l) :
    Price q (p.render c l) :=
  h.price_needle _ Flag.lin_render Flag.Clear.price_render s g

end

section
variable (p c)

theorem tt_zero : p.tt c 0 = 0 :=
  funext (fun w => (p.needle c w).lin_label.map_zero)

theorem tt_add (y z) : p.tt c (y+z) = p.tt c y + p.tt c z :=
  funext (fun w => (p.needle c w).lin_label.map_add ..)

theorem tt_sub (y z) : p.tt c (y-z) = p.tt c y - p.tt c z :=
  funext (fun w => (p.needle c w).lin_label.map_sub ..)

theorem lead_zero : p.lead c 0 = 0 :=
  funext (fun w => (p.needle c w).lin_lead.map_zero)

theorem lead_add (y z) : p.lead c (y+z) = p.lead c y + p.lead c z :=
  funext (fun w => (p.needle c w).lin_lead.map_add ..)

theorem lead_sub (y z) : p.lead c (y-z) = p.lead c y - p.lead c z :=
  funext (fun w => (p.needle c w).lin_lead.map_sub ..)

theorem rest_zero : p.rest c 0 = 0 :=
  funext (fun w => (p.needle c w).lin_rest.map_zero)

theorem rest_add (y z) : p.rest c (y+z) = p.rest c y + p.rest c z :=
  funext (fun w => (p.needle c w).lin_rest.map_add ..)

theorem rest_sub (y z) : p.rest c (y-z) = p.rest c y - p.rest c z :=
  funext (fun w => (p.needle c w).lin_rest.map_sub ..)

theorem make_zero : p.make c 0 = 0 :=
  funext (fun w => (p.needle c w).lin_make.map_zero)

theorem make_add (y z) : p.make c (y+z) = p.make c y + p.make c z :=
  funext (fun w => (p.needle c w).lin_make.map_add ..)

theorem make_sub (y z) : p.make c (y-z) = p.make c y - p.make c z :=
  funext (fun w => (p.needle c w).lin_make.map_sub ..)

theorem render_zero : p.render c 0 = 0 :=
  funext (fun w => (p.needle c w).lin_render.map_zero)

theorem render_add (y z) : p.render c (y+z) = p.render c y + p.render c z :=
  funext (fun w => (p.needle c w).lin_render.map_add ..)

theorem render_sub (y z) : p.render c (y-z) = p.render c y - p.render c z :=
  funext (fun w => (p.needle c w).lin_render.map_sub ..)

end

theorem rest_eq (p : SetUp) (c f) : p.rest c f = f - p.render c (p.tt c f) := rfl

theorem rest_self (e : p.tt c f = 0) : p.rest c f = f := by
  rw [p.rest_eq, e, render_zero, sub_zero]

variable {g : Surface}

theorem trimmed.zero : p.trimmed c 0 := fun _ => SW.slice_zero _

theorem trimmed.add (s : p.trimmed c f) (t : p.trimmed c g) : p.trimmed c (f+g) :=
  fun w => (s w).add (t w)

theorem trimmed.sub (s : p.trimmed c f) (t : p.trimmed c g) : p.trimmed c (f-g) :=
  fun w => (s w).sub (t w)

namespace Wax
variable [ArcTheory] [Factory]

omit [ArcTheory] [Factory] in
theorem trim (s : p.Wax c f)
    (e : ∀ {w}, p.OnAir c w → SW.Slice (p.needle c w).v (f w)) : p.trimmed c f := by
  intro w
  by_cases h : p.OnAir c w
  · exact e h
  · rw [s.dark h]
    exact SW.slice_zero _

theorem trim_render (s : p.Wax c l) (h : p.Dressed) : p.trimmed c (p.render c l) :=
  (s.render h).trim fun e => (h.needle_clear e).slice_render _

theorem trim_rest (s : p.Wax c f) (h : p.Dressed) (t : p.trimmed c f) :
    p.trimmed c (p.rest c f) :=
  t.sub ((s.tt h).trim_render h)

theorem trim_lead [SW.Theory] (s : p.Wax c f) (h : p.Dressed) :
    p.trimmed c (p.lead c f) :=
  (s.lead h).trim fun e => (h.needle_clear e).slice_lead _

omit [ArcTheory] [Factory] in
theorem ext {A : Type} [Zero A] [SMul KC A] [Arcs A] {f g : Air → A}
    (s : p.Wax c f) (t : p.Wax c g) (e : ∀ {w}, p.OnAir c w → f w = g w) : f = g :=
  funext fun w => by
    by_cases h : p.OnAir c w
    · exact e h
    · rw [s.dark h, t.dark h]

theorem tt_render (s : p.Wax c l) (h : p.Dressed) (e : p.sec c = true) :
    p.tt c (p.render c l) = l :=
  ((s.render h).tt h).ext s fun k => (h.needle_clear k).label_render e _

theorem tt_lead [SW.Theory] (s : p.Wax c f) (h : p.Dressed) :
    p.tt c (p.lead c f) = 0 :=
  ((s.lead h).tt h).ext .zero fun k => (h.needle_clear k).label_lead _

theorem tt_rest (s : p.Wax c f) (h : p.Dressed) : p.tt c (p.rest c f) = 0 :=
  ((s.rest h).tt h).ext .zero fun k => (h.needle_clear k).label_rest _

theorem rest_render (s : p.Wax c l) (h : p.Dressed) : p.rest c (p.render c l) = 0 :=
  ((s.render h).rest h).ext .zero fun k => (h.needle_clear k).rest_render _

end Wax

/-! ## Differentiating amplitudes -/

/-- Constant-direction derivative. -/
def jog (v : Air) (l : Stereo) : Stereo := fun w => difZ l w v

section

omit [Request] [Design] [Forecast] in
theorem jog_zero (v) : jog v 0 = 0 :=
  funext fun _ => difZ_const ..

omit [Request] [Design] [Forecast] in
theorem jog_period {a} (e : ∀ w, l (w+a) = l w) (v w) : jog v l (w+a) = jog v l w :=
  difZ_congr_line (.of_forall fun _ => by rw [add_right_comm, e])

variable [ElemTheory] [ArcTheory]

namespace Wax

variable (s : p.Wax c l) (h : p.OK)
include s h

omit [ArcTheory] in
theorem center (w) : HolAt l w := (s.airy h _).at_box mem_box_self

theorem jog_sub {k} (t : p.Wax c k) (v) : jog v (l-k) = jog v l - jog v k :=
  funext fun w => (s.center h w).difZ_sub (t.center h w) v

omit [ElemTheory] [ArcTheory] in
theorem jog_dark {w} (e : ¬p.OnAir c w) (v) : jog v l w = 0 := by
  have g := ((WideZ.box _ _).near mem_box_self).mono (s.hush h e)
  exact (difZ_congr g v).trans (difZ_const ..)

private theorem jog_strip (v w) :
    let r := fun u => -p.hissPhase c u
    jog v (p.waxOff c l) w -
      (KC.I * (2*↑K.pi) * ↑(difZ r w v)) • p.waxOff c l w = p.waxOff c (jog v l) w := by
  intro r
  have g : HolAt r w := (p.hissPhase_hol c).atZ_of_univ.neg
  have d := ((g.hasDifZ v).wave.smul' ((s.center h w).hasDifZ v)).difZ
  unfold jog waxOff
  rw [d, smul_smul, mul_comm _ (KC.wave _)]
  simp only [mul_assoc, r, add_sub_cancel_left]

theorem jog (v) : p.Wax c (jog v l) where
  dark e := s.jog_dark h e v
  refrain e := jog_period (s.refrain e) v
  period e w _ i := jog_period (fun _ => s.period e _ i) v w
  on {w} e := by
    let r := fun u => -p.hissPhase c u
    have g : Hol r (box p.humid w) := (p.hissPhase_hol c).neg
    have d : Hol (fun u => (↑(difZ r u v) : KC)) (box p.humid w) :=
      fun {_} a b => (g.hol_difZ_const (.box ..) v a b).ofK
    have a := s.on e
    exact ((a.hol_difZ_const (.box ..) v).sub
      (((Hol.const _).mul d).smul' a)).congr (fun _ _ => s.jog_strip h v _)

end Wax

variable [TransferTheory] [FilterTheory] {L : p.S.Clause → Stereo} {v : p.S.Clause → Air}

theorem DiscWax.jog (s : p.DiscWax L) (h : p.OK) (g : Lifts v) :
    p.DiscWax (fun c => jog (v c) (L c)) where
  wax c := (s.wax c).jog h _
  lifts := by
    obtain ⟨r, hr⟩ := (Set.finite_range p.airy).bddAbove
    refine LiftsOn.difZ_family (r := r) (f := fun i : p.S.Clause × Air => L i.1)
      ?_ ?_ LiftsOn.id.snd (.post LiftsOn.id.fst g)
    · exact (LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post s.lifts
    · exact fun _ _ => ((s.wax _).airy h _).mono (disc_subset_box fun i => hr ⟨i, rfl⟩)

end

/-! ## In the second clock -/

section
omit [Request] [Design] [Forecast]

def cue (w : Air) (x : K) : Air := Function.update w 3 x

theorem cue_at (w x) : cue w x 3 = x := Function.update_self ..

theorem cue_ne {j : Fin 6} (h : j ≠ 3) (w x) : cue w x j = w j := Function.update_of_ne h ..

theorem cue_cue (w x y) : cue (cue w x) y = cue w y := Function.update_idem ..

theorem cue_same (w) : cue w (w 3) = w := by simp [cue]

theorem cue_add (w v x y) : cue (w+v) (x+y) = cue w x + cue v y := by
  funext i; by_cases h : i = 3
  · simp [h, cue_at]
  · simp [cue_ne h]

theorem cue_incr (w x y) : cue w (x+y) = cue w x + Pi.single 3 y := by
  funext i; by_cases h : i = 3
  · simp [h, cue_at]
  · simp [cue_ne h, h]

theorem cue_shift (w : Air) (x) : cue w (w 3+x) = w + Pi.single 3 x := by
  rw [cue_incr, cue_same]

theorem cue_turn (w t v x) :
    cue (w+refrainAir t v) x = cue w x + refrainAir t v := by
  have e := cue_add w (refrainAir t v) x (refrainAir t v 3)
  rwa [cue_same, show refrainAir t v 3 = 0 from rfl, add_zero] at e

theorem stub_cue (w x) : stub (cue w x) = stub w := by simp [stub, cue]

theorem cue_box {r} {w u} (g : u ∈ box r w) {x y} (e : High (r 3) (x-y)) :
    cue u x ∈ box r (cue w y) := by
  intro i; by_cases h : i = 3
  · simpa [h, cue_at] using e
  · simpa [cue_ne h] using g i

theorem hol_cue {x} {U} (g : Hol x U) : Hol (fun w => cue w (x w)) U := by
  rw [hol_pi_iff]
  intro i; by_cases h : i = 3
  · simpa [h, cue_at] using g
  · simp_rw [cue_ne h]
    exact Hol.id.apply i

theorem lift_cue {A R : Type} [Reps A R] {w : A → Air} {x U} (g : LiftsOn w U) (e : LiftsOn x U) :
    LiftsOn (fun i => cue (w i) (x i)) U := by
  apply LiftsOn.pi
  intro i; by_cases h : i = 3
  · simpa [h, cue_at] using e
  · simpa [cue_ne h] using g.apply i

variable {A : Type}

def Static (f : Air → A) : Prop := ∀ w x, f (cue w x) = f w

theorem Static.shift {f : Air → A} (h : Static f) (w x) : f (w + Pi.single 3 x) = f w :=
  cue_shift w x ▸ h w (w 3+x)

theorem Static.of_shift {f : Air → A} (h : ∀ w x, f (w + Pi.single 3 x) = f w) : Static f := by
  intro w x
  rw [← add_sub_cancel (w 3) x, cue_shift, h]

theorem Static.sub [Sub A] {f g : Air → A} (s : Static f) (t : Static g) :
    Static (f-g) := fun w x => congrArg₂ (· - ·) (s w x) (t w x)

theorem Static.jog (s : Static l) (v) : Static (jog v l) :=
  .of_shift fun _ _ => jog_period (fun _ => s.shift ..) v _

/-- Unit shift in the η slot. -/
def cueLever : Air := Pi.single 3 1

theorem lever_smul (t : K) : t • cueLever = Pi.single 3 t := by
  funext i
  by_cases e : i = 3 <;> simp [cueLever, e]

theorem cue_dif (l w) : jog cueLever l w = difZ (fun t => l (cue w t)) (w 3) 1 :=
  difZ_congr_line (.of_forall fun _ => by simp [lever_smul, cue_shift])

end

theorem needle_cue (w x) : p.needle c (cue w x) = p.needle c w := by simp [needle, stub_cue]

theorem on_cue (e : p.role c = .old) (w x) : p.OnAir c (cue w x) ↔ p.OnAir c w := by
  unfold OnAir
  rw [cue_ne (by decide), stub_cue]
  exact ⟨fun a => site_old a (played_old e) _, fun a => site_old a (played_old e) _⟩

section

open Primer

variable {A R : Type} [AddCommGroup A] {f g : Air → A}

theorem waxOff_old [Module KC A] (e : p.role c = .old) :
    p.waxOff c f = f := by
  funext w
  simp [waxOff, hissPhase, Stage.secondary, played_old e, KC.wave_zero]

variable [Arcs A]

theorem Wax.hol_old [Module KC A] (s : p.Wax c f) (h : p.OK) (e : p.role c = .old) (w) :
    Hol f (box p.humid w) :=
  waxOff_old (f := f) e ▸ s.hol h w

theorem Wax.per_cue [SMul KC A] (s : p.Wax c f) (e : p.role c = .old) (w) :
    PeriodicZ (fun t => f (cue w t)) := by
  intro x z hz
  dsimp only
  rw [cue_incr, s.period e _ (cartInt_k.mp hz)]
section

omit [Request] [Design] [Forecast]

variable [Module K A] [Prices A] [Cart A]

/-- Mean in η, used on old clauses. -/
def dust (f : Air → A) (w : Air) : A := ∫ᶻ t, f (cue w t) ∂unitZ

/-- Mean-free primitive in η. -/
def whirl (f : Air → A) (w : Air) : A := pit (fun t => f (cue w t)) (w 3)

theorem static_dust : Static (dust f) := fun w x => by simp [dust, cue_cue]

theorem Static.dust_self (s : Static f) : dust f = f := by
  funext w
  simpa [dust, s w] using unitZ_const (A := K) (f w)

theorem dust_add (f g : Air → A) : dust (f+g) = dust f + dust g :=
  funext fun _ => integralZ_add ..

theorem dust_sub (f g : Air → A) : dust (f-g) = dust f - dust g :=
  funext fun _ => integralZ_sub ..

theorem dust_zero : dust (0 : Air → A) = 0 :=
  Static.dust_self fun _ _ => rfl

theorem whirl_sub (f g : Air → A) : whirl (f-g) = whirl f - whirl g :=
  funext fun _ => pit_sub ..

theorem whirl_cue (f : Air → A) (w) :
    (fun t => whirl f (cue w t)) = pit (fun t => f (cue w t)) := by
  funext t; simp [whirl, cue_cue, cue_at]

section
variable {B : Type} [AddCommGroup B] [Arcs B] [Module K B] [Prices B] [Cart B]
  [Module KC A] [Module KC B] [IsScalarTower K KC A] [IsScalarTower K KC B]

theorem integral_mapC {i : Type} (μ : MeasureZ i) (h : i → A) {op : A → B}
    (lin : IsLinearMap KC op) :
    op (integralZ μ h) = ∫ᶻ t, op (h t) ∂μ :=
  map_integralZ _ _ (lin.mk' op |>.restrictScalars K)

theorem dust_needle {n : Air → A → B} (q : ∀ w t, n (cue w t) = n w)
    (lin : ∀ w, IsLinearMap KC (n w)) :
    dust (fun w => n w (f w)) = fun w => n w (dust f w) := by
  funext w; simp [dust, q, integral_mapC _ _ (lin w)]

theorem dust_smul (a : KC) (f : Air → A) : dust (a • f) = a • dust f :=
  dust_needle (f := f) (n := fun _ x => a • x) (fun _ _ => rfl)
    (fun _ => ⟨smul_add _, smul_comm _⟩)

end

variable [Reps A R]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [AddCommGroup A] [Arcs A] [Module K A] [Prices A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem lift_cued (lf : Lifts f) (w) : Lifts (fun t => f (cue w t)) :=
  (lift_cue (.const w) .id).post lf

variable [IntegrationTheory] [GenericTheory]

theorem price_dust {q} (lf : Lifts f) (g : Price q f) : Price q (dust f) :=
  fun w => price_avg (lift_cued lf w) fun _ _ => g _

theorem price_whirl {q} (lf : Lifts f) (g : Price q f) : Price q (whirl f) :=
  fun w => price_pit (lift_cued lf w) (fun _ => g _) _

variable {I T : Type} [Reps I T] {F : I → Air → A}

theorem lift_dust (lf : Lifts (Function.uncurry F)) :
    Lifts (Function.uncurry fun i => dust (F i)) :=
  LiftsOn.integralZ_finite ((LiftsOn.id.fst.fst.pair
    (lift_cue LiftsOn.id.fst.snd LiftsOn.id.snd)).post lf)

theorem lift_whirl (lf : Lifts (Function.uncurry F)) :
    Lifts (Function.uncurry fun i => whirl (F i)) :=
  lift_pit (F := fun (i : I × Air) t => F i.1 (cue i.2 t)) ((LiftsOn.id.fst.fst.pair
    (lift_cue LiftsOn.id.fst.snd LiftsOn.id.snd)).post lf) (LiftsOn.id.snd.apply 3)

end

-- Back at one old clause.

variable [Module K A] [Prices A] [Cart A] [Reps A R]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] [IntegrationTheory] [GenericTheory]

variable [Module KC A]

namespace Wax
variable (s : p.Wax c f)
include s

theorem dust_whirl (e : p.role c = .old) (lf : Lifts f) : dust (whirl f) = 0 := by
  funext w
  rw [dust, whirl_cue]
  exact mean_pit (lift_cued lf w) (s.per_cue e w)

omit [GenericTheory] in
theorem dust (h : p.OK) (e : p.role c = .old) (lf : Lifts f) :
    p.Wax c (dust f) where
  dark {w} d := by
    unfold SetUp.dust
    simp [show ∀ t, f (cue w t) = 0 from fun t => s.dark ((on_cue e w t).not.mpr d)]
  refrain g w :=
    integralZ_congr fun _ _ => by rw [cue_turn, s.refrain g]
  period _ _ _ _ := static_dust.shift ..
  on {w} _ := by
    rw [waxOff_old e]
    apply hol_integralZ
    · exact fun t _ => (s.hol_old h e (cue w t)).comp (hol_cue (.const _))
        (fun _ d => cue_box d (by rw [sub_self]; exact .zero))
    · exact fun u _ => ((lift_cued lf u).restrict _).integrableZ

omit [GenericTheory] in
theorem whirl (h : p.OK) (e : p.role c = .old) (lf : Lifts f) :
    p.Wax c (whirl f) where
  dark {w} d := by
    unfold SetUp.whirl
    simp [show ∀ t, f (cue w t) = 0 from fun t => s.dark ((on_cue e w t).not.mpr d), pit_const]
  refrain g w := by
    unfold SetUp.whirl
    simp only [cue_turn, s.refrain g, Pi.add_apply,
      show ∀ u v, refrainAir u v 3 = 0 from fun _ _ => rfl, add_zero]
  period _ w i hi := by
    rw [← cue_shift]
    exact (congrFun (whirl_cue _ _) _).trans
      (pit_periodic (s.per_cue e _) _ _ (cartInt_k.mpr hi))
  on {w} _ := by
    rw [waxOff_old e]
    unfold SetUp.whirl pit
    apply hol_integralZ
    · intro t _
      refine (Hol.const _).smul ((s.hol_old h e (cue w (t+w 3))).comp
        (hol_cue ((Hol.const _).add (Hol.id.apply 3))) (fun u d => cue_box d ?_))
      rw [add_sub_add_left_eq_sub]
      exact d 3
    · intro u _
      exact ((lift_tiltKernel.smul ((LiftsOn.id.add (.const (u 3))).post
        (lift_cued lf u))).restrict _).integrableZ

end Wax

end

theorem cue_whirl [IntegrationTheory] (s : p.Wax c l)
    (e : p.role c = .old) (lf : Lifts l) :
    jog cueLever (whirl l) = l - dust l := by
  funext w
  rw [cue_dif, whirl_cue, (Primer.dif_pit (lift_cued lf w) (s.per_cue e w) _).difZ]
  rw [cue_same]
  rfl

section
variable (p c)

theorem dust_tt (f) : dust (p.tt c f) = p.tt c (dust f) :=
  dust_needle (n := fun w => (p.needle c w).label) (f := f)
    (fun _ _ => by rw [needle_cue]) (fun _ => (p.needle _ _).lin_label)

theorem dust_lead (f) : dust (p.lead c f) = p.lead c (dust f) :=
  dust_needle (n := fun w => (p.needle c w).lead) (f := f)
    (fun _ _ => by rw [needle_cue]) (fun _ => (p.needle _ _).lin_lead)

theorem dust_rest (f) : dust (p.rest c f) = p.rest c (dust f) :=
  dust_needle (n := fun w => (p.needle c w).rest) (f := f)
    (fun _ _ => by rw [needle_cue]) (fun _ => (p.needle _ _).lin_rest)

theorem dust_make (f) : dust (p.make c f) = p.make c (dust f) :=
  dust_needle (n := fun w => (p.needle c w).make) (f := f)
    (fun _ _ => by rw [needle_cue]) (fun _ => (p.needle _ _).lin_make)

theorem dust_render (f) : dust (p.render c f) = p.render c (dust f) :=
  dust_needle (n := fun w => (p.needle c w).render) (f := f)
    (fun _ _ => by rw [needle_cue]) (fun _ => (p.needle _ _).lin_render)

end

set_option backward.isDefEq.respectTransparency.types false in
theorem trimmed_iff :
    p.trimmed c f ↔ ∀ w, (∀ i j, f w j i = f w i j) ∧ ∀ i, f w i 0 = 0 := by
  change (∀ w, (f w).IsSymm ∧ f w *ᵥ Pi.single 0 1 = 0) ↔ _
  simp [Matrix.IsSymm.ext_iff, funext_iff]

omit [Request] [Design] [Forecast] in
theorem integral_entries {A : Type} (μ : MeasureZ A) (m : A → KM) (i j) :
    integralZ μ m i j = ∫ᶻ t, m t i j ∂μ :=
  integral_mapC (op := fun a => a i j) μ m ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem trim_dust (s : p.trimmed c f) : p.trimmed c (dust f) := by
  rw [trimmed_iff] at *
  intro w
  simp only [dust, integral_entries]
  refine ⟨fun i j => integralZ_congr fun _ _ => (s _).1 i j, fun i => ?_⟩
  simp [show ∀ w, f w i 0 = 0 from fun _ => (s _).2 _]

/-! Sometimes take the mean just on the old clauses. -/

open Classical in
def matte (p : SetUp) (c : p.S.Clause) (f : Surface) : Surface :=
  if p.role c = .old then dust f else f

theorem matte_old (e : p.role c = .old) (f) : p.matte c f = dust f := ite_eq_left e

theorem matte_id (e : p.role c ≠ .old) (f) : p.matte c f = f := ite_eq_right e

theorem matte_sub (p : SetUp) (c f g) :
    p.matte c (f-g) = p.matte c f - p.matte c g := by
  unfold matte
  split
  · exact dust_sub ..
  · rfl

theorem OK.glue_old (h : p.OK) {A R B T : Type} [Reps A R] [Reps B T]
    {c : A → p.S.Clause} {f : A → B} (g : Lifts c)
    (old : ∀ {V}, (∀ i ∈ V, p.role (c i) = .old) → LiftsOn f V)
    (new : ∀ {V}, (∀ i ∈ V, p.role (c i) ≠ .old) → LiftsOn f V) :
    Lifts f :=
  h.glue_role g (fun _ => old)
    (fun _ _ _ _ _ e => new fun i hi => by rw [e i hi]; simp)
    (fun _ _ _ _ _ e => new fun i hi => by rw [e i hi]; simp)
    (fun _ e => new fun i hi => by rw [e i hi]; simp)

theorem DiscWax.matte [IntegrationTheory] [GenericTheory] (s : p.DiscWax F) (h : p.OK) :
    p.DiscWax (fun c => p.matte c (F c)) where
  wax c := by
    by_cases e : p.role c = .old
    · rw [matte_old e]
      exact (s.wax c).dust h e (s.lift c)
    · rw [matte_id e]
      exact s.wax c
  lifts := by
    apply h.glue_old LiftsOn.id.fst
    · exact fun e => ((lift_dust s.lifts).restrict _).congr fun i hi =>
        congrFun (matte_old (e i hi) _).symm i.2
    · exact fun e => (s.lifts.restrict _).congr fun i hi =>
        congrFun (matte_id (e i hi) _).symm i.2

end

/-!
# Track: Primitives on straight tracks

Approximate secular right inverses for the old and pure-leg
parts. Use retarded integrals on straight characteristics.
Charts `Air` include clock parameters so these operations are
plain integrals.

* Preserve envelope regularity through the full secondary strip
  by fixing propagation **gap** instead of starting time.
* Old, low part (mean in η): subtract a smooth switch times the
  obstruction, giving extinction both before and after. The
  hinge guarantee and connectedness ensure no loss of support,
  even for fine slot/layout control including at floors.
* For a pure new leg instead we use an exit taper (later in this file).

-/

open ZoomCalc T.Glide E.Place
open scoped Matrix

section
open Primer

variable [Zoom]

/-! ## Characteristic coordinates -/

def tangent (v : K) : Air := ![0, 0, 0, 0, v, 1]

def track (v : K) (w : Air) (s : K) := w + (s - w 5) • tangent v

theorem tangent_last (v) : tangent v 5 = 1 := rfl

theorem track_last (v w s) : track v w s 5 = s := by
  simp [track, tangent_last]

theorem track_chain (v w t s) : track v (track v w t) s = track v w s := by
  conv_lhs => rw [track, track_last, track, add_assoc, ← add_smul]
  rw [show t - w 5 + (s - t) = s - w 5 by abel]
  rfl

theorem track_same (v w) : track v w (w 5) = w := by simp [track]

theorem track_ride (v w t) : track v w (w 5+t) = w + t • tangent v := by simp [track]

theorem track_shift {b : Air} (e : b 5 = 0) (v w s) :
    track v (w+b) s = track v w s + b := by
  unfold track
  rw [Pi.add_apply, e, add_zero, add_right_comm]

theorem jog_track (v l w) :
    jog (tangent v) l w = difZ (fun s => l (track v w s)) (w 5) 1 :=
  difZ_congr_line (.of_forall fun _ => by simp [track_ride])

theorem hol_track (v s) {U} : Hol (fun w => track v w s) U :=
  Hol.id.add (((Hol.const _).sub (Hol.id.apply _)).smul (.const _))

theorem lift_tangent : Lifts tangent := by
  apply LiftsOn.pi; intro i
  fin_cases i
  all_goals first | exact .const _ | exact .id

theorem lift_track {A R : Type} [Reps A R] {U} {v : A → K} {w s}
    (x : LiftsOn v U) (y : LiftsOn w U) (z : LiftsOn s U) :
    LiftsOn (fun i => track (v i) (w i) (s i)) U :=
  y.add ((z.sub (y.apply 5)).smul (x.post lift_tangent))

/-- Retarded primitive. -/
def replay (v : K) (l : Stereo) (w : Air) :=
  history (fun s => l (track v w s)) (w 5)

/-- Total along the ray. -/
def deltaTape (v : K) (l : Stereo) (w : Air) :=
  ∫ᶻ s, l (track v w s) ∂volumeZ

theorem delta_chain (v l w t) : deltaTape v l (track v w t) = deltaTape v l w := by
  simp [deltaTape, track_chain]

theorem replay_sub (v l k) : replay v (l-k) = replay v l - replay v k :=
  funext fun _ => history_sub _

theorem delta_sub (v l k) : deltaTape v (l-k) = deltaTape v l - deltaTape v k :=
  funext fun _ => integralZ_sub ..

section
variable {v : K} {l : Stereo} {w : Air}

theorem replay_zero (h : ∀ s, l (track v w s) = 0) : replay v l w = 0 :=
  box_vanish fun _ _ => h _

theorem delta_dark (h : ∀ s, l (track v w s) = 0) : deltaTape v l w = 0 := by
  simp [deltaTape, h]

theorem replay_period {b : Air} (e : b 5 = 0) (h : ∀ w, l (w+b) = l w) :
    replay v l (w+b) = replay v l w := by
  unfold replay
  simp only [track_shift e, h, Pi.add_apply, e, add_zero]

theorem delta_period {b : Air} (e : b 5 = 0) (h : ∀ w, l (w+b) = l w) :
    deltaTape v l (w+b) = deltaTape v l w := by
  simp only [deltaTape, track_shift e, h]

theorem lift_line (g : Lifts l) (v w) :
    Lifts (fun s => l (track v w s)) :=
  (lift_track (.const v) (.const w) .id).post g

variable [IntegrationTheory]

theorem dif_replay (g : Lifts l) (t) :
    HasDifZ (fun s => replay v l (track v w s)) t 1 (l (track v w t)) := by
  simp only [replay, track_chain, track_last]
  exact dif_history (lift_line g v w) t

theorem jog_replay (g : Lifts l) :
    jog (tangent v) (replay v l) w = l w := by
  rw [jog_track, (dif_replay g _).difZ, track_same]

theorem lift_replay {I R : Type} [Reps I R] {l : I → Stereo} {v : I → K}
    (g : Lifts (Function.uncurry l)) (gv : Lifts v) :
    Lifts (Function.uncurry fun i => replay (v i) (l i)) := by
  let f (x : I × Air) s := l x.1 (track (v x.1) x.2 s)
  exact lift_history (F := f) ((LiftsOn.id.fst.fst.pair
    (lift_track (LiftsOn.id.fst.fst.post gv) LiftsOn.id.fst.snd LiftsOn.id.snd)).post g)
    (LiftsOn.id.snd.apply 5)

end

variable [Request] [Design] [Forecast] {p : SetUp}
  {c : p.S.Clause} {l : Stereo}

namespace Wax
variable (a : p.Wax c l)
include a

theorem short_line (v w) : Short (fun s => l (track v w s)) := by
  intro s e
  rw [← track_last v w s]
  exact (a.support e).1.2

variable [IntegrationTheory] {q : ℝ}

theorem price_replay [GenericTheory] (g : Lifts l) (u : Price q l) (v) :
    Price q (replay v l) :=
  fun w => (a.short_line v w).price_history (lift_line g v w) (fun _ => u _) _

theorem price_deltaTape (g : Lifts l) (u : Price q l) (v) :
    Price q (deltaTape v l) :=
  fun w => (a.short_line v w).price_total (lift_line g v w) (fun _ => u _)

end Wax

theorem DiscWax.lift_deltaTape [IntegrationTheory] {L : p.S.Clause → Stereo} {v : p.S.Clause → K}
    (a : p.DiscWax L) (gv : Lifts v) :
    Lifts (Function.uncurry fun c => deltaTape (v c) (L c)) := by
  let f (x : p.S.Clause × Air) s := L x.1 (track (v x.1) x.2 s)
  exact lift_total (F := f) ((LiftsOn.id.fst.fst.pair
    (lift_track (LiftsOn.id.fst.fst.post gv) LiftsOn.id.fst.snd LiftsOn.id.snd)).post a.lifts)
    (fun x => (a.wax x.1).short_line _ _)

/-! ## The gap kernel -/

omit [Request] [Design] [Forecast] in
theorem box_add_air {r} {w u : Air} (d : u ∈ box r w) (b) : u+b ∈ box r (w+b) := by
  intro i; simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using d i

theorem small_s {w u : Air} (g : Price 0 (w 5)) (d : u ∈ box p.humid w) : Price 0 (u 5) := by
  have a := (d 5).price.mono (show 0 ≤ p.humid 5 from p.width_pos.le)
  exact sub_add_cancel (u 5) (w 5) ▸ a.add g

def wakePhase (p : SetUp) (c : p.S.Clause) (v t : K) (w : Air) :=
  p.hissPhase c (w + t • tangent v) - p.hissPhase c w

theorem wake_hol (v t) {U} : Hol (p.wakePhase c v t) U :=
  ((p.hissPhase_hol c).comp (Hol.id.add (.const _)) (Set.mapsTo_univ ..)).sub (p.hissPhase_hol c)

theorem slot_slide (p : SetUp) (a : p.S.Tx) i v w t :
    p.S.offset a i (stub (w + t • tangent v)) =
      p.S.offset a i (stub w) + t * (v - p.S.vx a i) := by
  simp [Stage.offset, stub, tangent]
  ring

theorem wake_phase {a} (e : p.S.atTx c = some a) (v t w) :
    p.wakePhase c v t w = p.S.key c second * p.S.keyFreq p.t.y a (w 3) *
      (t * (v - p.S.vx a second)) := by
  simp only [wakePhase, hissPhase, Stage.secondary, e]
  rw [slot_slide, show (w+t • tangent v) 3 = w 3 from by simp [tangent], mul_add, add_sub_cancel_left]

variable {w u : Air} {v t : K}

theorem OK.wake_high (h : p.OK) (g : Price 0 v) (gt : Price 0 t) (d : u ∈ box p.humid w) :
    High 0 (p.wakePhase c v t u - p.wakePhase c v t w) := by
  cases e : p.S.atTx c with
  | none => simp [wakePhase, hissPhase, Stage.secondary, e]
  | some a =>
    rw [wake_phase e, wake_phase e, ← sub_mul, ← mul_sub]
    have m := g.sub (h.ready.ruling.travel a second)
    exact (((Price.intCast _).mul_high (p.freq_sub _ (d 3))).mul_price (gt.mul m)).mono (by norm_num)

namespace Wax

variable (s : p.Wax c l) (h : p.OK)
include s h

variable [ElemTheory]

/-- Fixed-gap kernel. Dark for large gap, otherwise
the secondary mismatch sweeps only a high difference. -/
theorem echo_hol (g : Price 0 v) (gw : Price 0 (w 5)) (t : K) :
    Hol (p.waxOff c (fun u => l (u + t • tangent v))) (box p.humid w) := by
  by_cases gt : Price 0 t
  · have a := (hol_wave (p.wakePhase c v t w)).comp (wake_hol v t)
      (U := box p.humid w) (fun _ d => h.wake_high g gt d)
    have b := (s.hol h _).comp (Hol.id.add (.const (t • tangent v)))
      (U := box p.humid w) (fun _ d => box_add_air d _)
    refine (a.smul' b).congr (fun u _ => ?_)
    simp only [waxOff, wakePhase, smul_smul, ← KC.wave_add]
    rw [sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  · refine (Hol.const 0).congr fun u d => ?_
    rw [waxOff, s.dark, smul_zero]
    intro e
    have a : Price 0 ((u + t • tangent v) 5) := e.1.2
    exact gt (by simpa [tangent_last] using a.sub (small_s gw d))

variable [IntegrationTheory]

theorem replay_hol (g : Price 0 v) (gw : Price 0 (w 5)) (lf : Lifts l) :
    Hol (p.waxOff c (replay v l)) (box p.humid w) := by
  let μ := boxZ (-mon (-1)) (0:K)
  let W (u) (t : K) := p.waxOff c (fun z => l (z+t • tangent v)) u
  have H : Hol (fun u => integralZ μ (W u)) (box p.humid w) := by
    apply hol_integralZ (fun t _ => s.echo_hol h g gw t)
    intro u _
    have : Lifts (W u) :=
      (LiftsOn.const _).smul (((LiftsOn.const u).add (LiftsOn.id.smul (.const _))).post lf)
    exact (this.restrict _).integrableZ
  refine H.congr fun u d => ?_
  have e : replay v l u = ∫ᶻ t, l (u+t • tangent v) ∂μ := by
    rw [replay, (s.short_line v u).history_gap (lift_line lf v u) (small_s gw d)
      (show (-1:ℝ) < 0 from by norm_num)]
    exact integralZ_congr fun t _ => by rw [add_comm, track_ride]
  dsimp only
  rw [waxOff, e]
  exact (integral_mapC (op := fun x => KC.wave (-p.hissPhase c u) • x) _ _
    ⟨smul_add _, smul_comm _⟩).symm

end Wax

theorem track_box (g : Price 0 v) (d : u ∈ box p.humid w) (t) :
    track v u t ∈ box p.humid (track v w t) := by
  intro i
  simp only [track, Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← sub_smul,
    sub_sub_sub_cancel_left]
  apply (d i).add
  have h : High (width p.t.y) (w 5 - u 5) := by rw [← neg_sub]; exact (d 5).neg
  fin_cases i
  all_goals simp [tangent, humid]
  · simpa only [add_zero] using h.mul_price g
  · exact h

theorem Wax.delta_hol [IntegrationTheory]
    (s : p.Wax c l) (h : p.OK) (e : p.role c = .old)
    (g : Price 0 v) (lf : Lifts l) (w) :
    Hol (deltaTape v l) (box p.humid w) :=
  hol_integralZ (fun _ _ => (s.hol_old h e _).comp (hol_track _ _)
    (fun _ d => track_box g d _))
    (fun _ _ => integrableZ_volumeZ.mpr ⟨lift_line lf _ _, 0, s.short_line _ _⟩)

/-! ## Hinge for old clauses -/

section
omit [Request] [Design] [Forecast]

def riseBy (d a x : K) := K.smoothTransition ((x-a)*d⁻¹)

def doorway (d : K) := riseBy d (-2*d)

variable {d a x : K}

theorem riseBy_zero (s : 0 < d) (e : x ≤ a) : riseBy d a x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) (inv_pos.mpr s).le)

theorem riseBy_one (s : 0 < d) (e : a + d ≤ x) : riseBy d a x = 1 :=
  K.smoothTransition.one_of_one_le (by rwa [← div_eq_mul_inv, one_le_div s, le_sub_iff_add_le'])

theorem riseBy_hol [ElemTheory] {q} (b : Low q d) (a t) : Hol (riseBy d a) (disc q t) := by
  refine (hol_smoothTransition ((t-a)*d⁻¹)).comp
    ((Hol.id.sub (.const _)).mul (.const _)) ?_
  intro u hu
  rw [mem_disc, ← sub_mul, sub_sub_sub_cancel_right]
  exact ((mem_disc.mp hu).mul_price b.inv).mono (by simp)

theorem door_one (s : 0 < d) (e : -d ≤ x) : doorway d x = 1 :=
  riseBy_one s (by simpa [neg_mul, two_mul])

theorem door_lower (s : 0 < d) (e : doorway d x ≠ 0) : -2*d ≤ x :=
  le_of_not_gt fun g => e (riseBy_zero s g.le)

theorem lift_doorway (d) : Lifts (doorway d) :=
  ((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition

end

variable (p)

abbrev pivot (c : p.S.Clause) := p.S.meeting (p.S.ray c)
abbrev oldVel (c : p.S.Clause) := p.C.vx (p.S.ray c)
abbrev axle := p.S.ε ^ 3

def hingeOld (c : p.S.Clause) := riseBy p.axle (p.pivot c)

def clickOld (c : p.S.Clause) (t : K) := difZ (p.hingeOld c) t 1

theorem hingeOld_price (c t) : Price 0 (p.hingeOld c t) := Price.smoothTransition _

variable {p}

namespace OK
variable (h : p.OK)
include h

theorem axle_pos : 0 < p.axle := pow_pos h.ready.stage.chart.pos _

theorem axle_exact : ExactPrice 0 p.axle := by
  simpa only [mul_zero] using h.ready.stage.chart.exact.pow 3

theorem lift_hingeOld : Lifts (Function.uncurry p.hingeOld) :=
  ((LiftsOn.id.snd.sub ((LiftsOn.id.fst.post h.lift_ray).post h.ready.ruling.lifts)).mul
    (.const _)).smoothTransition

theorem lift_oldVel : Lifts p.oldVel := h.lift_ray.post h.ready.cast.published.vx

theorem oldVel_price (c) : Price 0 (p.oldVel c) := h.ready.cast.vx _

variable [ElemTheory]

theorem hinge_hol (c t) : Hol (p.hingeOld c) (disc 0 t) := riseBy_hol h.axle_exact.2 _ _

theorem hinge_air (c w) : Hol (fun u : Air => p.hingeOld c (u 5)) (box p.humid w) :=
  (h.hinge_hol c (w 5)).comp (Hol.id.apply 5) fun _ d => (d 5).mono p.width_pos.le

variable [ArcTheory]

theorem dif_hinge (c t) : HasDifZ (p.hingeOld c) t 1 (p.clickOld c t) :=
  (show HolAt (p.hingeOld c) t from ⟨_, h.hinge_hol ..⟩).hasDifZ 1

theorem price_clickOld (c t) : Price 0 (p.clickOld c t) := by
  simpa [clickOld] using (h.hinge_hol c t).price_difZ_disc
    (fun _ _ => p.hingeOld_price ..) mem_disc_self Price.one

end OK

variable (p)

/-- Extract coupon coordinates. -/
def punchAt (c : p.S.Clause) (w : Air) : Coupon :=
  ![w 0, w 1, w 2, p.C.offset (p.S.ray c) (stub w)]

theorem redeem_punch (c w s) :
    p.redeem c (p.punchAt c w) s (w 3) = track (p.oldVel c) w s := by
  funext i
  fin_cases i <;> simp [punchAt, redeem, track, tangent]
  simp [stub, Cast.offset, oldVel, Theater.oldX]
  ring

theorem punch_same (c w) : p.redeem c (p.punchAt c w) (w 5) (w 3) = w := by
  rw [redeem_punch, track_same]

theorem redeem_cue (c z s t t') :
    cue (p.redeem c z s t) t' = p.redeem c z s t' := by
  funext i; fin_cases i <;> simp [redeem, cue]

theorem offset_redeem (c z s t) :
    p.C.offset (p.S.ray c) (stub (p.redeem c z s t)) = z 3 := by
  simp [Cast.offset, stub, redeem, Theater.oldX]

theorem punch_redeem (c z s t) : p.punchAt c (p.redeem c z s t) = z := by
  rw [punchAt, offset_redeem]
  funext i
  fin_cases i <;> rfl

theorem track_redeem (c z s t s') :
    track (p.oldVel c) (p.redeem c z s t) s' = p.redeem c z s' t := by
  rw [← redeem_punch, punch_redeem]
  rfl

theorem redeem_turn (c z s t x y) :
    p.redeem c (z + ![x, y, 0, 0]) s t = p.redeem c z s t + refrainAir x y := by
  simp [redeem, refrainAir]

theorem redeem_hol (c s t) {U} : Hol (fun z => p.redeem c z s t) U := by
  rw [hol_pi_iff]
  intro i
  fin_cases i
  · exact Hol.id.apply 0
  · exact Hol.id.apply 1
  · exact Hol.id.apply 2
  · exact Hol.const t
  · exact ((Hol.id.apply 3).add (.const _)).add (.const _)
  · exact Hol.const s

theorem redeem_box (c s t) {z z'} (d : z' ∈ box p.coupon z) :
    p.redeem c z' s t ∈ box p.humid (p.redeem c z s t) := by
  intro i
  fin_cases i
  · exact d 0
  · exact d 1
  · exact d 2
  · simp [redeem]
  · simpa [redeem, Theater.oldX, humid, coupon] using d 3
  · simp [redeem]

variable {p}

theorem OK.lift_redeem {A R : Type} [Reps A R] {U} {c : A → p.S.Clause} {z s t}
    (h : p.OK) (hc : LiftsOn c U) (hz : LiftsOn z U) (hs : LiftsOn s U) (ht : LiftsOn t U) :
    LiftsOn (fun i => p.redeem (c i) (z i) (s i) (t i)) U := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact hz.apply 0
  · exact hz.apply 1
  · exact hz.apply 2
  · exact ht
  · exact ((hz.apply 3).add ((hc.post h.lift_ray).post h.ready.cast.published.bias)).add
      ((hc.post h.lift_oldVel).mul hs)
  · exact hs

theorem on_redeem (e : p.role c = .old) (z s t) :
    p.OnAir c (p.redeem c z s t) ↔ s ∈ p.t.step (p.S.ray c) (z 2) (z 3) := by
  constructor
  · intro g; exact ⟨g.1, g.2.1, g.2.2.old (played_old e)⟩
  · rintro ⟨a, b, g⟩
    exact ⟨a, b, fun _ => g, fun _ k => by rw [played_old e] at k; cases k⟩

theorem foot_redeem (e : p.role c = .old) {z s t} (g : p.OnAir c (p.redeem c z s t)) :
    p.t.Foot (p.S.ray c) (z 2) (z 3) :=
  let a := g.2.2.old (played_old e)
  ⟨a.slot, p.offset_redeem c z s t ▸ a.offset⟩

/-- Raw seal, total impulse on a coupon of old demodulated TT
components. We will use with a second-clock-averaged source,
so evaluate at zero second clock. -/
def memoOld (p : SetUp) (c : p.S.Clause) (l : Stereo) (z : Coupon) :=
  deltaTape (p.oldVel c) l (p.redeem c z 0 0)

theorem memo_sub (p : SetUp) (c l l') : p.memoOld c (l-l') = p.memoOld c l - p.memoOld c l' :=
  funext fun _ => congrFun (delta_sub ..) _

theorem memo_total (p : SetUp) (c l z) :
    p.memoOld c l z = ∫ᶻ s, l (p.redeem c z s 0) ∂volumeZ := by
  simp [memoOld, deltaTape, track_redeem]

theorem memo_punch (s : Static l) (w) :
    p.memoOld c l (p.punchAt c w) = deltaTape (p.oldVel c) l w := by
  rw [memo_total, deltaTape]
  exact integralZ_congr fun t _ => by
    rw [← redeem_punch, ← s _ (w 3), redeem_cue]

namespace Wax

variable (s : p.Wax c l)
include s

theorem memo_support (e : p.role c = .old) {z}
    (g : p.memoOld c l z ≠ 0) : p.t.Foot (p.S.ray c) (z 2) (z 3) := by
  by_contra d
  exact g (delta_dark fun _ => by
    rw [track_redeem]
    exact s.dark fun k => d (foot_redeem e k))

theorem memo_refrain {x y} (g : p.refrain x y) (z) :
    p.memoOld c l (z + ![x, y, 0, 0]) = p.memoOld c l z := by
  simp only [memo_total, redeem_turn, s.refrain g]

variable [IntegrationTheory]

theorem memo_hol (h : p.OK) (e : p.role c = .old) (lf : Lifts l) (z) :
    Hol (p.memoOld c l) (box p.coupon z) :=
  (s.delta_hol h e (h.oldVel_price _) lf _).comp (p.redeem_hol c 0 0)
    (fun _ d => p.redeem_box _ _ _ d)

theorem price_memo (lf : Lifts l) {q} (u : Price q l) : Price q (p.memoOld c l) :=
  fun _ => s.price_deltaTape lf u _ _

end Wax

theorem DiscWax.lift_memo [IntegrationTheory] {L} (s : p.DiscWax L) (h : p.OK) :
    Lifts (Function.uncurry fun c => p.memoOld c (L c)) :=
  (LiftsOn.id.fst.pair (h.lift_redeem LiftsOn.id.fst LiftsOn.id.snd
    (.const 0) (.const 0))).post (s.lift_deltaTape h.lift_oldVel)

/-! ## Corrected old primitive -/

def fillOld (p : SetUp) (c : p.S.Clause) (l : Stereo) (w : Air) : Lane :=
  replay (p.oldVel c) l w - p.hingeOld c (w 5) • deltaTape (p.oldVel c) l w

theorem fillOld_sub (p : SetUp) (c l k) : p.fillOld c (l-k) = p.fillOld c l - p.fillOld c k := by
  funext w
  simp only [fillOld, replay_sub, delta_sub, Pi.sub_apply, smul_sub]
  rw [sub_sub_sub_comm]

theorem fillOld_period {b : Air} (e : b 5 = 0) (h : ∀ w, l (w+b) = l w) (w) :
    p.fillOld c l (w+b) = p.fillOld c l w := by
  rw [fillOld, fillOld, replay_period e h, delta_period e h, Pi.add_apply, e, add_zero]

theorem static_fillOld (s : Static l) : Static (p.fillOld c l) :=
  .of_shift fun _ _ => fillOld_period (by simp) (fun _ => s.shift ..) _

variable [IntegrationTheory]

namespace Wax
variable (s : p.Wax c l)
include s

theorem dark_fillOld (h : p.OK) (e : p.role c = .old)
    (lf : Lifts l) (d : ¬p.OnAir c w) : p.fillOld c l w = 0 := by
  let z := p.punchAt c w
  let S := p.t.step (p.S.ray c) (z 2) (z 3)
  have up {t} (q : l (track (p.oldVel c) w t) ≠ 0) :
      p.OnAir c (p.redeem c z t (w 3)) := by
    rw [p.redeem_punch]
    exact s.support q
  by_cases ft : p.t.Foot (p.S.ray c) (z 2) (z 3)
  · have rise t (g : |t-p.pivot c| ≤ p.axle) : t ∈ S := h.ready.ruling.hinge ft g
    refine (s.short_line _ w).hinge (lift_line lf _ _)
      (rise (p.pivot c) ?_) (rise (p.pivot c + p.axle) ?_) h.ready.ruling.step
      (fun _ q => (on_redeem e ..).mp (up q))
      (fun g => riseBy_zero h.axle_pos g.le) (fun g => riseBy_one h.axle_pos g.le) ?_
    · simpa using h.axle_pos.le
    · rw [add_sub_cancel_left, abs_of_pos h.axle_pos]
    · rw [← on_redeem e z _ (w 3), punch_same]
      exact d
  · have m t : l (track (p.oldVel c) w t) = 0 :=
      by_contra fun q => ft (foot_redeem e (up q))
    rw [fillOld, replay_zero m, delta_dark m, smul_zero, sub_self]

theorem price_fillOld [GenericTheory] (lf : Lifts l) {q} (u : Price q l) :
    Price q (p.fillOld c l) := by
  intro w
  refine (s.price_replay lf u _ _).sub ?_
  rw [← zero_add q]
  exact (p.hingeOld_price ..).smul (s.price_deltaTape lf u _ _)

theorem fillOld [ElemTheory] (h : p.OK) (e : p.role c = .old) (lf : Lifts l) :
    p.Wax c (p.fillOld c l) where
  dark := s.dark_fillOld h e lf
  refrain d := fillOld_period rfl (s.refrain d)
  period _ _ _ i := fillOld_period (by simp) (fun _ => s.period e _ i) _
  on {w} d := by
    have a := s.replay_hol h (h.oldVel_price c) d.1.2 lf
    rw [waxOff_old e] at a ⊢
    exact a.sub ((h.hinge_air ..).smul (s.delta_hol h e (h.oldVel_price _) lf w))

end Wax

theorem DiscWax.lift_fillOld {L} (s : p.DiscWax L) (h : p.OK) :
    Lifts (Function.uncurry fun c => p.fillOld c (L c)) := by
  have proj : Lifts (fun a : p.S.Clause × Air => (a.1, a.2 5)) :=
    LiftsOn.id.fst.pair (LiftsOn.id.snd.apply 5)
  have read := proj.post h.lift_hingeOld
  exact (lift_replay s.lifts h.lift_oldVel).sub (read.smul (s.lift_deltaTape h.lift_oldVel))

/-- Exact old secular defect, paid by an entry on the raw seal. -/
theorem jog_fillOld [ArcTheory] [ElemTheory] (h : p.OK) (lf : Lifts l)
    (s : Static l) (w) :
    jog (tangent (p.oldVel c)) (p.fillOld c l) w =
      l w - p.clickOld c (w 5) • p.memoOld c l (p.punchAt c w) := by
  let v := p.oldVel c
  have d := (dif_replay (v := v) (w := w) lf (w 5)).sub
    ((h.dif_hinge c (w 5)).smul (.const (deltaTape v l w)))
  rw [smul_zero, add_zero, track_same] at d
  rw [memo_punch s, jog_track]
  simp only [fillOld, track_last, delta_chain]
  exact d.difZ

end

/-! ## Pure-leg aperture

The taper has two purposes:
* finish support toward negative depth in pure-leg forward
  primitives (there is no obstruction subtraction there),
* allow lifts without extending the geometry by hand.

On Pure, a prescribed footprint passes the support test wherever
the aperture is nonzero.
-/

variable [Zoom] [Request] [Design] [Forecast] (p : SetUp)

def footLeg (t : p.S.Tx) (i : Leg) (w : Air) :=
  p.S.Foot p.t.y t i (w 2) (w 3) (p.S.offset t i (stub w))

def flare (x : K) := doorway p.halo (-|x|)

def apertureP (c : p.S.Clause) (z : K4) :=
  doorway p.S.depth ((p.pane c).port z 2)

def aperture (c : p.S.Clause) (w : Air) :=
  p.flare (w 4)*p.flare (w 5)*p.apertureP c (p.haloStub w)

theorem price_aperture (c w) : Price 0 (p.aperture c w) := by
  exact (((Price.smoothTransition _).mul (.smoothTransition _)).mul
    (.smoothTransition _)).mono (by simp)

theorem lift_flare : Lifts p.flare :=
  LiftsOn.id.abs.neg.post (lift_doorway _)

theorem aperture_thru (c w x y) :
    p.aperture c (w + refrainAir x y) = p.aperture c w := by
  simp [aperture, haloStub, refrainAir]

variable {p} {x y : K} {c : p.S.Clause} {t : p.S.Tx} {i : Leg}
  {n : ℤ} {w u : Air}

namespace OK
open scoped XPay
variable (h : p.OK)
include h

theorem lift_aperture : Lifts (Function.uncurry p.aperture) := by
  have w : Lifts (fun i : p.S.Clause × Air => i.2) := LiftsOn.id.snd
  refine (((w.apply 4).post p.lift_flare).mul ((w.apply 5).post p.lift_flare)).mul ?_
  have a := h.ready.port_ray.comp ((LiftsOn.id.fst.post h.lift_ray).pair
    (w.post p.lift_halo)) (fun _ _ => h.halo_patch _)
  exact (a.apply 2).post (lift_doorway _)

theorem flare_one (e : |x| ≤ p.halo) : p.flare x = 1 := by
  exact door_one h.halo_pos (neg_le_neg e)

theorem flare_bound (e : p.flare x ≠ 0) : |x| ≤ p.halo+p.halo := by
  simpa [neg_mul, two_mul] using door_lower h.halo_pos e

theorem aperture_held (e : p.OnAir c w) : p.aperture c w = p.apertureP c (stub w) := by
  obtain ⟨a, b⟩ := h.bounded_at e
  simp [aperture, h.flare_one a, h.flare_one b, h.held e]

theorem humid_depth (e : p.OnAir c w) (d : u ∈ box p.humid w) :
    High (2*p.t.db) ((p.pane c).port (stub u) 2 - (p.pane c).port (stub w) 2) := by
  have dx : High 0 (stub u - stub w) := high_pi_iff.mpr (by
    intro i; fin_cases i
    · simp [stub]
    · simp [stub]
    · exact (d 4).mono p.width_pos.le
    · exact (d 5).mono p.width_pos.le)
  simpa using (h.iris c).through e.1 le_rfl dx

theorem aperture_hol [ElemTheory] (e : p.OnAir c w) :
    Hol (p.aperture c) (box p.humid w) := by
  have a := ((h.geometry c).hol.comp stub_hol (U := box p.humid w)
    (fun _ d => (h.onAir_move e d).1)).apply 2
  exact ((riseBy_hol h.ready.ruling.depth_exact.2 _ _).comp a
    (fun _ d => h.humid_depth e d)).congr fun _ d => (h.aperture_held (h.onAir_move e d)).symm

theorem aperture_one (e : p.OnAir c w) (g : p.Bright c w)
    (d : u ∈ box p.humid w) : p.aperture c u = 1 := by
  have a := (h.humid_depth e d).abs_lt h.ready.ruling.depth_exact.low
  rw [abs_of_pos h.ready.ruling.depth_pos] at a
  rw [h.aperture_held (h.onAir_move e d)]
  exact door_one h.ready.ruling.depth_pos ((abs_lt.mp a).1.le.trans (sub_le_self _ g.2.2))

theorem pass (g : p.aperture c w ≠ 0) :
    stub w ∈ Glass.patch ∧ -2*p.S.depth ≤ (p.pane c).port (stub w) 2 := by
  rw [aperture, mul_ne_zero_iff, mul_ne_zero_iff] at g
  have a := p.halo_self (h.flare_bound g.1.1) (h.flare_bound g.1.2)
  rw [← a]
  exact ⟨h.halo_patch _, door_lower h.ready.ruling.depth_pos g.2⟩

theorem leg_ray (e : p.role c = .leg t i n) : p.S.ray c = p.S.onRay t :=
  (h.ready.book.roster.new (played_leg e).1.1).1

theorem leg_live (e : p.role c = .leg t i n)
    (a : stub w ∈ Glass.patch) (b : p.scene.workX ((p.pane c).port (stub w) 2)) :
    p.OnAir c w ↔ p.S.Fresh p.t.y t i (w 2) (w 3) (stub w) := by
  have l : p.t.Band ((p.pane c).port (stub w)) :=
    (p.scene.workX_bound b).trans
      (mul_le_mul_of_nonneg_right (by norm_num) p.scene.L_pos.le)
  have g := (h.ready.separation.site l (w 2) (w 3)).region (h.port c a) t (h.leg_ray e).symm
  rw [Stage.room, ← h.leg_ray e, (h.geometry c).left a] at g
  exact ⟨fun k => (h.ready.book.live_pure (played_leg e) g).mp k.2.2,
    fun k => ⟨a, b, (h.ready.book.live_pure (played_leg e) g).mpr k⟩⟩

theorem leg_foot (e : p.role c = .leg t i n) (a : p.OnAir c w) :
    p.footLeg t i w :=
  ((h.leg_live e a.1 a.2.1).mp a).foot

private theorem leg_work (a : -2*p.S.depth ≤ x) (b : x < 1e-20*p.t.L) :
    p.scene.workX x := by
  rw [p.scene.workX_iff]
  have k : 0 < p.t.L := p.scene.L_pos
  refine ⟨.of_le ?_, .of_le (b.le.trans
    (mul_le_mul_of_nonneg_right ?_ k.le))⟩
  · change -x ≤ 0.3*p.t.L
    linarith only [a, k, h.ready.ruling.depth_small]
  · norm_num

theorem leg_on_air (e : p.role c = .leg t i n) (ft : p.footLeg t i w)
    (a : stub w ∈ Glass.patch) (b : -2*p.S.depth ≤ (p.pane c).port (stub w) 2) :
    p.OnAir c w := by
  have l : (p.pane c).port (stub w) 2 < 1e-20*p.t.L := by
    rw [pane, h.leg_ray e]
    refine h.ready.ruling.small a (ft.offset.mono ?_)
    rw [Stage.footprint]; split
    · xpay p.t.y.pos []
    · exact le_rfl
  refine (h.leg_live e a (h.leg_work b l)).mpr ⟨ft, ?_⟩
  rw [← h.leg_ray e]
  intro r hr
  have g : K.real r < -2 := by simpa only [map_neg, map_ofNat] using K.real_strictMono hr
  exact (mul_le_mul_of_nonneg_right g.le h.ready.ruling.depth_pos.le).trans b

theorem leg_pass (e : p.role c = .leg t i n) (ft : p.footLeg t i w)
    (b : p.aperture c w ≠ 0) : p.OnAir c w :=
  h.leg_on_air e ft (h.pass b).1 (h.pass b).2

theorem leg_bright (e : p.role c = .leg t i n) (ft : p.footLeg t i w)
    (b : p.Bright c w) : p.OnAir c w :=
  h.leg_on_air e ft b.1 ((mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    h.ready.ruling.depth_pos.le).trans b.2.2)

end OK

/-! ## Launches on the pure tracks -/

variable (p)

theorem start_slide (t i w s) :
    p.startRow t i (track (p.S.vx t i) w s) = p.startRow t i w := by
  unfold startRow track
  rw [slot_slide]
  simp [tangent]

theorem footLeg_slide (t i w s) :
    p.footLeg t i (track (p.S.vx t i) w s) ↔ p.footLeg t i w := by
  unfold footLeg track
  rw [slot_slide]
  simp [tangent]

theorem start_turn (t i w x y) :
    p.startRow t i (w + refrainAir x y) = p.startRow t i w + ![x, y, 0, 0, 0] := by
  simp [startRow, refrainAir, stub]

theorem start_hol (t i) {U} : Hol (p.startRow t i) U := by
  rw [hol_pi_iff]; intro j
  fin_cases j
  · exact Hol.id.apply 0
  · exact Hol.id.apply 1
  · exact Hol.id.apply 2
  · exact Hol.id.apply 3
  · exact ((Hol.id.apply 4).sub (.const _)).sub
      ((Hol.const _).mul ((Hol.id.apply 5).sub (.const _)))

variable {p}

namespace OK

variable (h : p.OK)
include h

theorem offset_humid (d : u ∈ box p.humid w) (t i) :
    High (width p.t.y) (p.S.offset t i (stub u) - p.S.offset t i (stub w)) :=
  h.offset_sub _ _ (high_pi_iff.mpr (by intro j; fin_cases j; exact d 4; exact d 5))

theorem start_box (d : u ∈ box p.humid w) (t i) :
    p.startRow t i u ∈ box p.row (p.startRow t i w) := by
  intro j; fin_cases j
  exact d 0
  exact d 1
  exact d 2
  exact d 3
  exact h.offset_humid d _ _

theorem lift_start (i) : Lifts (fun a : p.S.Tx × Air => p.startRow a.1 i a.2) := by
  have v := h.ready.stage.public_
  have m := h.ready.cast.published
  have l : Lifts (fun a : p.S.Tx × Air => a.1) := LiftsOn.id.fst
  have r := (l.fst.post v.target).post m.ray
  have k := r.post h.ready.ruling.lifts
  have s := (r.post m.bias).add ((r.post m.vx).mul k)
  have a : Lifts (fun a : p.S.Tx × Air => a.2) := LiftsOn.id.snd
  apply LiftsOn.pi; intro j; fin_cases j
  · exact a.apply 0
  · exact a.apply 1
  · exact a.apply 2
  · exact a.apply 3
  · exact ((a.apply 4).sub s).sub ((l.post (v.vx i)).mul ((a.apply 5).sub k))

end OK

section
omit [Request] [Design] [Forecast]

/-- Positive-leg, negative-leg or silent launch. -/
def signedLeg (n : ℤ) (l : Lane) : Lane :=
  if n = 1 then l else if n = -1 then star l else 0

def starLane : Lane →ₗ[K] Lane where
  toFun := star
  map_add' := star_add
  map_smul' x y := by rw [star_smul, star_trivial]; rfl

theorem star_leg (n l) : star (signedLeg n l) = signedLeg (-n) l := by
  unfold signedLeg
  split_ifs <;> first | rfl | omega | simp

theorem signed_nonzero {l} (e : signedLeg n l ≠ 0) : n.natAbs = 1 ∧ l ≠ 0 := by
  unfold signedLeg at e
  split_ifs at e
  · exact ⟨by omega, e⟩
  · exact ⟨by omega, fun h => e (by rw [h, star_zero])⟩
  · exact (e rfl).elim

theorem signed_price {q l} (g : Price q l) (n) : Price q (signedLeg n l) := by
  unfold signedLeg
  split_ifs
  · exact g
  · exact fun j => (g j).conj
  · exact .zero

theorem lift_signed (n) : Lifts (signedLeg n) := by
  unfold signedLeg
  by_cases h : n = 1
  · simp_rw [ite_eq_left h]
    exact .id
  · simp_rw [ite_eq_right h]
    by_cases h : n = -1
    · simp_rw [ite_eq_left h]
      apply LiftsOn.pi; intro j
      exact (LiftsOn.id.apply j).conj
    · simp_rw [ite_eq_right h]
      exact .const _

end

def attackLeg (p : SetUp) (a : p.Launch) (t : p.S.Tx) (i : Leg) (n : ℤ) (w : Air) : Lane :=
  signedLeg n (a t i (p.startRow t i w))

theorem attack_slide (p : SetUp) (a t i n w s) :
    p.attackLeg a t i n (track (p.S.vx t i) w s) = p.attackLeg a t i n w := by
  simp [attackLeg, start_slide]

namespace Launched
variable {a : p.Launch} (g : p.Launched a)
include g

theorem attack_foot (e : p.attackLeg a t i n w ≠ 0) : p.footLeg t i w :=
  g.support (signed_nonzero e).2

theorem attack_turn (h : p.refrain x y) (t i n w) :
    p.attackLeg a t i n (w + refrainAir x y) = p.attackLeg a t i n w := by
  rw [attackLeg, start_turn, g.refrain h]; rfl

theorem attack_lift (h : p.OK) (i n) :
    Lifts (fun z : p.S.Tx × Air => p.attackLeg a z.1 i n z.2) :=
  ((LiftsOn.id.fst.pair (h.lift_start _)).post (g.lifts _)).post (lift_signed _)

omit g

private theorem link_nomark (e : p.role c = .leg t i 1) (ne : i ≠ Fan.mark) (w) :
    KC.wave (-p.hissPhase c w) = p.remove t i (p.startRow t i w) := by
  have q := (played_leg e).1
  simp only [hissPhase, Stage.secondary, q.1, q.2, one_smul, remove]
  by_cases k : i = second
  · subst i
    simp [note, trim, ne.symm, startRow]
  · simp [note, trim, k, Ne.symm k, ne.symm]

private theorem soft_tail (h : p.OK) (k : p.S.atTx c = some t)
    (f : Price (-width p.t.y) (p.S.keyFreq p.t.y t (w 3)))
    (on : p.OnAir c w) (d : u ∈ box p.humid w) :
    High 0 (-p.hissPhase c u - -p.hissPhase c w) := by
  simp only [hissPhase, Stage.secondary, k, mul_assoc]
  rw [neg_sub_neg, ← neg_sub, ← mul_sub]
  have f' := p.freq_sub t (d 3)
  have o := h.offset_price t second (h.onAir_move on d).1
  have l := h.offset_humid d t second
  have a := f'.mul_price o
  have b := f.mul_high l
  rw [sub_mul, add_zero] at a
  rw [mul_sub, neg_add_cancel] at b
  exact (((Price.intCast _).mul_high (a.sub_trans b)).mono (by simp)).neg

include g

variable [ElemTheory]

private theorem pos_hol (h : p.OK) (e : p.role c = .leg t i 1) (on : p.OnAir c w) :
    Hol (p.waxOff c (fun u => a t i (p.startRow t i u))) (box p.humid w) := by
  have b := (g.hol t i _).comp (p.start_hol t i) (fun _ d => h.start_box d t i)
    (U := box p.humid w)
  by_cases ne : i ≠ Fan.mark
  · exact b.congr fun _ _ => by rw [waxOff, link_nomark e ne]
  · obtain rfl := not_ne_iff.mp ne
    simp only [remove, ite_eq_right mark_ne_second, one_smul] at b
    by_cases z : ∀ v ∈ box p.humid w, a t Fan.mark (p.startRow t Fan.mark v) = 0
    · exact (Hol.const 0).congr fun _ d => by rw [waxOff, z _ d, smul_zero]
    push Not at z
    obtain ⟨v, d, n⟩ := z
    have f := g.mark n
    refine Hol.smul' ((hol_wave (-p.hissPhase c v)).comp (p.hissPhase_hol c).neg
      (fun u d' => soft_tail h (played_leg e).1.1 f (h.onAir_move on d) ?_)) b
    rwa [box_eq d]

omit g [ElemTheory] in
private theorem star_phase (h : p.OK) (c w) :
    star (KC.wave (-p.hissPhase (p.S.flip c) w)) = KC.wave (-p.hissPhase c w) := by
  rw [show star (KC.wave _) = _ from KC.conj_wave _, neg_neg]
  unfold hissPhase Stage.secondary
  rw [h.ready.book.roster.flip_atTx, h.ready.book.roster.flip_key]
  cases p.S.atTx c <;> simp

theorem attack_hol (h : p.OK) (e : p.role c = .leg t i n) (on : p.OnAir c w) :
    Hol (p.waxOff c (p.attackLeg a t i n)) (box p.humid w) := by
  by_cases k : n = 1
  · subst n
    exact g.pos_hol h e on
  by_cases k' : n = -1
  · subst n
    have s : p.role (p.S.flip c) = .leg t i 1 := by
      simp [h.role_flip, e, VoiceAct.flip]
    refine ((g.pos_hol h s (h.onAir_flip.mpr on)).linear starLane).congr ?_
    intro u _
    change star (_ • _) = _
    rw [star_smul, star_phase h, waxOff, attackLeg, signedLeg, ite_eq_right k, ite_eq_left rfl]
  · refine (Hol.const 0).congr fun _ _ => ?_
    rw [waxOff, attackLeg, signedLeg, ite_eq_right k, ite_eq_right k', smul_zero]

end Launched

/-! ## Taper -/

variable (p)

def taper (c : p.S.Clause) (f : Stereo) (w : Air) := p.aperture c w • f w

def fillLeg (c : p.S.Clause) (v : K) (l : Stereo) : Stereo :=
  p.taper c (replay v l)

def kindle (c : p.S.Clause) (a : p.Launch) : Stereo :=
  match p.role c with
  | .leg t i n => p.taper c (p.attackLeg a t i n)
  | _ => 0

theorem fillLeg_sub (c v l k) : p.fillLeg c v (l-k) = p.fillLeg c v l - p.fillLeg c v k := by
  funext w
  simp [fillLeg, taper, replay_sub, smul_sub]

theorem kindle_cases (c) (a) : (∃ t i n, p.role c = .leg t i n) ∨ p.kindle c a = 0 := by
  unfold kindle
  cases p.role c
  · exact .inr rfl
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr rfl
  · exact .inr rfl

variable {p} {a : p.Launch} {l : Stereo} {q : ℝ}

theorem price_taper (u : Price q l) : Price q (p.taper c l) := by
  rw [← zero_add q]; exact fun _ => (p.price_aperture ..).smul (u _)

theorem Wax.price_fillLeg [IntegrationTheory] [GenericTheory]
    (s : p.Wax c l) (lf : Lifts l) (u : Price q l) (v) : Price q (p.fillLeg c v l) :=
  price_taper (s.price_replay lf u v)

theorem kindle_leg (e : p.role c = .leg t i n) (a) :
    p.kindle c a = p.taper c (p.attackLeg a t i n) := by rw [kindle, e]

theorem price_kindle_leg (e : p.role c = .leg t i n) (u : Price q (a t i)) :
    Price q (p.kindle c a) := by
  rw [kindle_leg e]
  exact price_taper fun _ => signed_price (u _) _

theorem price_kindle (u : Price q a) : Price q (p.kindle c a) := by
  rcases p.kindle_cases c a with ⟨_, _, _, e⟩ | e
  · exact price_kindle_leg e (u _ _)
  · rw [e]; exact .zero

theorem Quiet.kindle (s : p.Quiet a c) : p.kindle c a = 0 := by
  rcases p.kindle_cases c a with ⟨t, i, n, e⟩ | e
  · rw [kindle_leg e]
    funext w
    have z : p.attackLeg a t i n w = 0 := by
      by_contra q
      have m := signed_nonzero q
      exact m.2 (congrFun (s _ _ _ m.1 (played_leg e)) _)
    rw [taper, z, smul_zero]; rfl
  · exact e

theorem Launched.kindle_bright (s : p.Launched a) (h : p.OK)
    (e : p.role c = .leg t i 1) (b : p.Bright c w) :
    p.kindle c a w = a t i (p.startRow t i w) := by
  rw [kindle_leg e, taper]
  change _ = p.attackLeg a t i 1 w
  by_cases k : p.attackLeg a t i 1 w = 0
  · rw [k, smul_zero]
  rw [h.aperture_one (h.leg_bright e (s.attack_foot k) b) b mem_box_self, one_smul]

theorem OK.taper [ElemTheory] (h : p.OK) (e : p.role c = .leg t i n)
    (ft : ∀ {w}, l w ≠ 0 → p.footLeg t i w)
    (g : ∀ {x y}, p.refrain x y → ∀ w, l (w+refrainAir x y) = l w)
    (k : ∀ {w}, p.OnAir c w → Hol (p.waxOff c l) (box p.humid w)) :
    p.Wax c (p.taper c l) where
  dark {w} d := by
    by_cases z : l w = 0
    · rw [SetUp.taper, z, smul_zero]
    · have m : p.aperture c w = 0 :=
        by_contra fun r => d (h.leg_pass e (ft z) r)
      simp [SetUp.taper, m]
  refrain r w := by rw [SetUp.taper, SetUp.taper, aperture_thru, g r]
  period r := by rw [e] at r; cases r
  on a :=
    ((h.aperture_hol a).smul (k a)).congr fun _ _ => smul_comm ..

theorem Wax.fillLeg [ElemTheory] [IntegrationTheory]
    (s : p.Wax c l) (h : p.OK) (e : p.role c = .leg t i n) (lf : Lifts l) :
    p.Wax c (p.fillLeg c (p.S.vx t i) l) := by
  refine h.taper e ?_ (fun g _ => replay_period (b := refrainAir _ _) rfl (s.refrain g))
    (fun k => s.replay_hol h (h.ready.ruling.travel ..) k.1.2 lf)
  intro w g
  contrapose! g
  exact replay_zero fun _ => s.dark fun k => g ((p.footLeg_slide ..).mp (h.leg_foot e k))

theorem Launched.kindle [ElemTheory] (s : p.Launched a) (h : p.OK) :
    p.DiscWax (fun c => p.kindle c a) where
  wax c := by
    rcases p.kindle_cases c a with ⟨_, _, _, e⟩ | e
    · rw [kindle_leg e]
      exact h.taper e s.attack_foot (fun g => s.attack_turn g _ _ _) (s.attack_hol h e)
    · rw [e]
      exact .zero
  lifts := by
    apply h.glue_role LiftsOn.id.fst
    · exact fun _ e => (LiftsOn.const 0).congr fun x hx => by
        rw [Function.uncurry, SetUp.kindle, e x hx]; rfl
    · intro V _ t g i n e
      exact ((h.lift_aperture.restrict V).smul
        ((g.pair LiftsOn.id.snd).post (s.attack_lift h i n))).congr
        (fun x hx => congrFun (kindle_leg (e x hx) a).symm x.2)
    · exact fun _ _ _ _ _ e => (LiftsOn.const 0).congr fun x hx => by
        rw [Function.uncurry, SetUp.kindle, e x hx]; rfl
    · exact fun _ e => (LiftsOn.const 0).congr fun x hx => by
        rw [Function.uncurry, SetUp.kindle, e x hx]; rfl

theorem DiscWax.lift_fillLeg [IntegrationTheory] {L} (s : p.DiscWax L) (h : p.OK)
    {v : p.S.Clause → K} (g : Lifts v) :
    Lifts (Function.uncurry fun c => p.fillLeg c (v c) (L c)) :=
  h.lift_aperture.smul (lift_replay s.lifts g)

theorem OK.jog_taper (h : p.OK) (e : p.OnAir c w) (b : p.Bright c w) (l v) :
    jog v (p.taper c l) w = jog v l w := by
  unfold jog
  apply difZ_congr
  refine ((WideZ.box p.humid w).near mem_box_self).mono ?_
  intro u d
  exact show p.taper c l u = l u from by rw [SetUp.taper, h.aperture_one e b d, one_smul]

theorem jog_fillLeg [IntegrationTheory] (h : p.OK) (e : p.OnAir c w)
    (b : p.Bright c w) (lf : Lifts l) (v) :
    jog (tangent v) (p.fillLeg c v l) w = l w :=
  (h.jog_taper e b ..).trans (jog_replay lf)

theorem jog_kindle (h : p.OK) (k : p.role c = .leg t i n) (e : p.OnAir c w)
    (b : p.Bright c w) (a) :
    jog (tangent (p.S.vx t i)) (p.kindle c a) w = 0 := by
  rw [kindle_leg k, h.jog_taper e b, jog_track]
  simp only [attack_slide, difZ_const]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
