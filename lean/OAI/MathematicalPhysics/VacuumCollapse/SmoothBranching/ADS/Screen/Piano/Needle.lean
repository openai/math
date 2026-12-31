module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SolverForecast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRelay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTile
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneLinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Axis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Accuracy and stability of calibration

ADS qscreen: we assemble the conditions to initialize calibration,
using the tomography theorem, the matching bands at the screen and
basic price estimates for forecasts. We also check stability of
the access conditions under perturbing the wall momentum input.
The central connection and the forecast signal for the regular solution
are stable by amplifying that perturbation first (there is plenty of
room in mass powers).

This proves `ForecastTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Piano

set_option autoImplicit false

noncomputable section

section

open Wave Wave.Lab Echo ZoomCalc Kiosk
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Near - vertical axes -/

section

abbrev needle := lumen - (Bb + Jj)

def normalized (A : KV 3) : KV 3 := (A 2)⁻¹ • A

def tip (A : KV 3) := (KSph.toSph (normalized A)).val

variable {k : ℝ} {A B : KV 3}

theorem across {i} (h : Axled k A) (g : Price 20 (A i / A 2)) :
    Price (20 + needle) (A i) := by
  simpa only [div_mul_cancel₀ _ h.axial_ne] using g.mul h.scale.price

theorem cost (h : Axled k A) : Price needle A := by
  intro i
  fin_cases i
  · exact (across h h.first).mono (by price [])
  · exact (across h h.second).mono (by price [])
  · exact h.scale.price

theorem unit_end (h : Axled k A) : normalized A 2 = 1 :=
  inv_mul_cancel₀ h.axial_ne

theorem exact_axis (h : Axled k A) : ExactPrice 0 (normalized A) := by
  refine ⟨by simpa only [neg_add_cancel] using! h.scale.low.inv.smul (cost h), ?_⟩
  have e : ExactPrice 0 (normalized A 2) := unit_end h ▸ .one
  zprice [e]

theorem exact_rate (h : Axled k A) : ExactPrice needle (getRate A) := by
  simpa only [add_zero] using! h.scale.mul (exact_axis h).krad

theorem tip_pos (h : Axled k A) : Low 0 (1 + tip A 2) := by
  rw [tip, KSph.val_toSph (exact_axis h).ne_zero, Pi.smul_apply, unit_end h, smul_eq_mul, mul_one]
  zprice +sign [(exact_axis h).krad, krad_nonneg (normalized A)]

theorem preserve (h : Axled k A) (d : Price (life / 8) (B - A)) : Axled k B := by
  have di (i) : Price (life / 8) (B i - A i) := d i
  have e : ExactPrice needle (B 2) := by zprice [di 2, h.scale]
  have r i (g : Price 20 (A i / A 2)) : Price 20 (B i / B 2) :=
    by zprice [di i, across h g, e]
  exact ⟨e.ne_zero, by zprice [h.scale, h.axial_inv, e], r _ h.first, r _ h.second, e⟩

open Tile

variable [ArcTheory] [KmanTheory]

theorem axes_cell {X R : Type} [Reps X R] {S : Tile X} {a : X → KV 3}
    (g : S.Val a) (h : ∀ x ∈ S.dom, Axled k (a x)) :
    S.Cell 0 (getQ ∘ a) ∧ S.Cell 0 (getRate ∘ a) := by
  have f : S.Cell needle a := ⟨g, fun hx => cost (h _ hx)⟩
  have n : S.Cell 0 (fun x => normalized (a x)) := by
    simpa only [neg_add_cancel] using!
      ((f.apply 2).inv (fun _ hx => (h _ hx).scale.low)).smul f
  have r : S.Cell 0 (fun x => krad (normalized (a x))) := {
    lifts := n.lifts.post (lifts_krad _)
    eq := fun e => congrArg krad (n.eq e)
    arc := fun hp => (n.arc hp).krad (fun _ hz => exact_axis (h _ (S.mem hp hz)))
    price := fun hx => (n.price hx).krad
  }
  refine ⟨?_, ((f.apply 2).mul r).mono (by price [])⟩
  have t : S.Cell 0 (tip ∘ a) := by
    refine (((r.inv (fun _ hx => (exact_axis (h _ hx)).krad.low)).smul n).mono
      (by norm_num)).congr ?_
    intro x hx
    exact (KSph.val_toSph (exact_axis (h x hx)).ne_zero).symm
  have k' := (Cell.one.add (t.apply 2)).inv (fun _ hx => tip_pos (h _ hx))
  have e : S.Cell 0 (fun _ => (Pi.single 2 1 : KV 3)) :=
    .const (by intro i; by_cases hi : i = 2 <;> simp [hi, Price.zero, Price.one])
  have y := (t.vecMulVec e).sub (e.vecMulVec t)
  change S.Cell 0 (fun x => orient ((tip ∘ a) x))
  simp only [orient, axis_skew]
  have j : S.Cell 0 (fun _ => (1 : KMat 3 3)) := .const .one
  exact (j.add (y.mono (by norm_num))).add ((k'.smul (y.matMul y)).mono (by norm_num))

omit [ArcTheory] [KmanTheory] in
theorem mon_small (p : ℝ) (hp : 0 < p) : mon p ∈ delta :=
  (Price.mon p).high hp

theorem turn_diff (h : Axled k A) (d : Price (life / 4) (B - A)) :
    Price (life / 8) (getQ B - getQ A) := by
  let r := life / 8
  let u z := (mon (-r) * z) • (B - A)
  have f : slot.Cell r u :=
    (((Cell.const (Price.mon (-r))).mul Cell.slot_id).smul (.const d)).mono (by unfold r; price [])
  have t := (axes_cell ((Val.const A).add f.toVal) fun z hz =>
    preserve h (by rw [add_sub_cancel_left]; exact f.price hz)).1
  have g := (t.arc (show slot.path id from ⟨.id, Set.mapsTo_id _⟩)).price_sub
    (fun _ hz => t.price hz) (mon_small r (by unfold r; price [])) zero_mem_delta
    (by rw [sub_zero]; exact Price.mon r)
  simpa only [Function.comp_apply, id_eq, zero_add, u, mul_zero, zero_smul, add_zero,
    ← mon_add, neg_add_cancel, mon_zero, one_smul, add_sub_cancel] using g

variable [Loom]

theorem family {X R : Type} [Reps X R] {F : Family X} {A : X → KV 3}
    (v : F.Valid) (g : F.Item 0 A) (h : ∀ x ∈ F.dom, Axled F.k (A x)) :
    F.Item 0 (getQ ∘ A) ∧ F.Item 0 (getRate ∘ A) := by
  let S : Tile X := {
    dom := F.dom
    path := fun x => (∃ f, F.paths x f) ∨ (∃ y ∈ F.dom, x = fun _ => y)
    sync := fun x y => x ∈ F.dom ∧ x = y
    mem := by
      rintro x (⟨_, g⟩ | ⟨_, m, rfl⟩)
      · exact v.mapsTo g
      · exact fun _ _ => m
    src := And.left
    dst := by rintro _ _ ⟨m, rfl⟩; exact m
    const := fun g => .inr ⟨_, g, rfl⟩
    refl := fun m => ⟨m, rfl⟩
  }
  have e : S.Val A := {
    lifts := g.lifts
    arc := by
      rintro x (⟨_, i⟩ | ⟨_, _, rfl⟩)
      · exact g.arc i
      · exact .const _
    eq := fun j => congrArg A j.2
  }
  obtain ⟨c, d⟩ := axes_cell e h
  exact ⟨⟨fun _ m => c.price m, c.lifts, fun g => c.arc (.inl ⟨_, g⟩)⟩,
    ⟨fun _ m => d.price m, d.lifts, fun g => d.arc (.inl ⟨_, g⟩)⟩⟩

end

/-! ## Perturbing the momentum input -/

variable [Loom] {P : Plan} {σ : Speed} {k : ℝ} {p δ : WallTen}

def walk (P : Plan) (k : ℝ) : Family K where
  k := k
  plan := fun _ => P
  dom := delta
  paths := fun x f => x = id ∧ f = fun _ => id

theorem valid (v : P.Valid k) : (walk P k).Valid where
  lower := v.lower
  plan _ _ := v
  joint := v.strip.joint _
  mapsTo := by rintro _ _ ⟨rfl, _⟩; exact Set.mapsTo_id _
  slide := by rintro _ _ ⟨_, rfl⟩; exact v.strip.slide

/-- Leave headroom so the perturbation chord can be amplified by
an inverse power of mass. -/
abbrev span := life / 4

def chord (p δ : WallTen) (z : K) :=
  p + (mon (-span) * z) • δ

theorem first (p δ) : chord p δ 0 = p := by
  simp only [chord, mul_zero, zero_smul, add_zero]

theorem last (p δ) : chord p δ (mon span) = p + δ := by
  rw [chord, ← mon_add, neg_add_cancel, mon_zero, one_smul]

section

variable [PhasePaletteTheory] (o : BaseDoor k P σ p) (d : P.Signal k (life / 2) δ)
include o d

theorem door {z} (hz : z ∈ delta) : BaseDoor k P σ (chord p δ z) :=
  { o with
    face := o.face.add (d.face.const_smul _)
    signal := o.signal.add (d.signal.smul _)
    cost θ x := (o.cost θ x).add ((((Price.mon _).mul (High.price hz)).smul (d.price θ x)).mono
      (by price [])) }

theorem door_family :
    UseOpen (walk P k) (lumen / 2 - PredMeter) (fun _ => σ) (chord p δ) where
  valid := valid o.valid
  cold _ _ := o.cold
  enough := o.openDoor.enough
  speed := ⟨fun _ _ => o.openDoor.speed, .const _, fun _ => .const _⟩
  signal _ hz := (door o d hz).signal
  face := by
    refine Family.Face.mk (fun _ hz => (door o d hz).face) (fun _ hz => (door o d hz).cost) ?_ ?_
    · exact (LiftsOn.id.snd.post o.face.regularZ.liftsOn).add
        (((LiftsOn.const _).mul LiftsOn.id.fst).smul (LiftsOn.id.snd.post d.face.regularZ.liftsOn))
    · rintro _ _ ⟨rfl, rfl⟩ θ x
      exact (Arc.const _).add (((Arc.const _).mul Arc.id).smul (.const _))

variable [ArcTheory] [Tidy] [TidyTheory] [FrameTheory]

theorem perturb :
    Price span (centerConn (regular P.s σ (p + δ)) - centerConn (regular P.s σ p)) ∧
    SigCost (life / 8) (lamp (regular P.s σ (p + δ)) - lamp (regular P.s σ p)) := by
  have f : MovingFrame (walk P k) (fun z => regular P.s σ (chord p δ z)) :=
    (door_family o d).frame
  have h : (walk P k).paths id (fun _ => id) := ⟨rfl, rfl⟩
  have m := mon_small span (by price [])
  have g : Price span (mon span - 0) := by rw [sub_zero]; exact Price.mon _
  constructor
  · simpa only [id_eq, first, last, zero_add] using
      (f.conn.arc h).price_sub (fun _ hz => f.conn.price _ hz) m zero_mem_delta g
  · intro t
    have e := (f.lamp.arc h t).price_sub (fun _ hz => f.lamp.price _ hz t) m zero_mem_delta g
    simp only [id_eq, first, last] at e
    exact e.mono (by price [])

end

/-! ## Forecast comparison -/

variable {q : Pilot} {r : Reader} {μ : Marks} {κ χ : Signal}

theorem tone (h : μ.Sync P κ) : Tone ⟨q, r, some μ⟩ κ where
  lifts := h.lifts
  per := h.periodic
  off := nofun
  on M e t := by
    cases Option.some.inj e
    exact (h.wide t).mono (fun _ => Or.inr)

theorem tested (read : r.Ok) {g} (h : μ.Fit P g) : Tested ⟨q, r, some μ⟩ μ where
  reader := read
  inv_cost := h.inv_cost
  time_pos := h.time_pos
  time_cost := h.time_cost
  time_small := h.time_small
  ang_pos := h.ang_pos
  ang_cost := h.ang_cost
  ang_small := h.ang_small
  tone i := tone (h.ticks_sync i)
  tick_cost := h.ticks_cost

omit [Loom] in
theorem has_reader : ∃ r : Reader, r.Ok :=
  ⟨⟨0, Fin.elim0, fun _ => 0⟩, (fun i => Fin.elim0 i), .const _, fun _ _ => Price.zero⟩

variable [Tidy] [TidyTheory] [FrameTheory]

abbrev room (k : ℝ) : ℝ := c 122 * k

theorem light (o : BaseDoor k P σ p) (h : Axled k (centerConn (regular P.s σ p))) :
    Lamp (room k) (regular P.s σ p) where
  low := by price [o.valid.lower]
  high := by price [o.ceiling]
  lifts := o.bell_lamp.lifts
  cost t := (o.bell_lamp.price t).mono (by price [o.valid.lower])
  axes := by
    have e := price_getQ (by norm_num) h.axial_ne h.first h.second
    simpa only [sub_add_cancel] using (e.mono (by norm_num : (0 : ℝ) ≤ 20)).add Price.one

variable [Feedback] [RelayTheory]

section
variable [PhasePaletteTheory] [ArcTheory] [KmanTheory]

theorem stable {M} (h : Enabled q k P σ p M χ) (d : P.Signal k (life / 2) δ) :
    Enabled q k P σ (p + δ) M χ := by
  have o := h.toBaseDoor
  have o' := door o d (mon_small span (by price []))
  rw [last] at o'
  obtain ⟨a, l⟩ := perturb o d
  have b := preserve h.axled (a.mono (by price []))
  refine ⟨o', h.worthy, b, h.absent, fun μ m => ?_⟩
  obtain ⟨f, g⟩ := h.present μ m
  -- pred_stable is packaged for an arbitrary choice of reader.
  obtain ⟨_, r0⟩ := has_reader
  have n := RelayTheory.pred_stable rfl (tested (q := q) r0 f) (light o h.axled) (light o' b)
    l (turn_diff h.axled a) ⟨f.pred_zero, f.pred_jac⟩
  exact ⟨{ f with pred_zero := n.zero, pred_jac := n.jac }, g⟩

omit [Feedback] [RelayTheory] in
theorem axes_thin {M p₁ p₂} (h : Enabled q k P σ p₁ M χ)
    (g : Enabled q k P σ p₂ M χ)
    (d : ∀ θ x, Price (life / 2) (p₁ θ x - p₂ θ x)) :
    High q.width
      (getQ (centerConn (regular P.s σ p₁)) - getQ (centerConn (regular P.s σ p₂))) := by
  have f : P.Signal k (life / 2) (p₁ - p₂) :=
    ⟨h.signal.sub g.signal, h.face.sub g.face, d⟩
  have a := (perturb g.toBaseDoor f).1
  rw [add_sub_cancel] at a
  exact (turn_diff g.axled a).high (by price [h.worthy.width_hi])

end

theorem calibrate {b a}
    (h : Enabled q k P σ p (some μ) χ)
    (scout : Scout q r)
    (cast : Cast q k P (regular P.s σ p) b a)
    (near : NearPilot q (here b.Q a.sound))
    (inside : Inside ⟨q, r, none⟩ σ b.Q a.sound)
    (clean : Kin.SameB ftn (Kin.clean q σ.ν ftn b.Q a.sound.1 a.sound.2) 0) :
    let N : Panel := ⟨q, r, some μ⟩
    let c := here b.Q a.sound
    Cal N c ∧
    ReadingForecast P (regular P.s σ p) μ (record N c) ∧
    ∀ κ v, μ.Sync P κ → (∀ t, Price v (κ t)) →
      Price (v - room k) (record N c κ) := by
  intro N c
  have budget : Budget k (s 500) := ⟨by price [h.ceiling], le_rfl⟩
  have band := cast.picture.bands _ budget
  let pole : KS2 := KSph.toSph 0
  have lapseCost T :
      Price (life - lumen) (dialL c.2 T - lapse (regular P.s σ p)) :=
    ((band.knob T pole).snd.fst.mono (by price []) :
      Price (life - lumen) (dialL c.2 T - b.lapse (ftn * T))).sub_trans
      ((band.lap _).mono (by price []))
  have rateCost T :
      Price (2 * life - lumen) (dialV c.2 T - ftn * b.omega) :=
    (band.knob T pole).snd.snd.mono (by price [])
  have acc : Accurate N c (regular P.s σ p) := {
    electric T := by rw [← cast.axes]; exact scout.accuracy h.unmarked cast inside clean T
    lapse T := (lapseCost T).sub_trans (lapseCost 0).sub_symm
    rate T := (rateCost T).sub_trans (rateCost 0).sub_symm
  }
  have f := (h.present μ rfl).1
  obtain ⟨cal, x, hx, e, u⟩ := predict (N := N) h.worthy inside.wide near rfl (tested scout.ok f)
    (light h.toBaseDoor h.axled) ⟨f.pred_zero, f.pred_jac⟩ acc
  exact ⟨cal, ⟨x, hx, e, fun κ hs v g => (u κ (tone hs) v g).2⟩,
    fun κ v hs g => (u κ (tone hs) v g).1⟩

variable [PhasePaletteTheory] [ArcTheory] [KmanTheory]

public theorem forecastTheory : ForecastTheory where
  stable := stable
  axes_thin := axes_thin
  exact_rate := exact_rate
  family := family
  calibrate := calibrate

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Piano.forecastTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Piano
