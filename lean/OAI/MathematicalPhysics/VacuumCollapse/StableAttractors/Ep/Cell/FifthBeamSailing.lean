module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGrabAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamScript
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Propagation and reading at cuts

Estimates about propagation along ducts and the `grab` prescription of
`Transfer`. The `sailMap` propagator is exact for the leading covariant
transport in a duct. We read traces by using this map between the actual
cut and a nearby reference time. This includes controlling the aperture
cutoff `rayBelt` and checking support and symmetry properties.

Here:

* some vocabulary for pointwise power estimates on cell views;
* propagation estimates;
* reading traces (`Reading`, `HasCut` namespace); behind `TraceAPI`.

Continue in `Flow` for evolution in a cell (writing from traces,
propagating forcing).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section
@[expose] public section

open scoped Price

open Fifth ER Filter MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Isotropic estimates

Vocabulary here for the calculus: `Pin s b` and `IMap s t`
are also known as `K.Sym s b` and `K.Wander s (-t)`.
-/

section

variable {E F G H ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Pointwise isotropic symbol, cap s, exponent b. -/
abbrev Pin (s b : ℝ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.g.Sym ⊤ f x (fun _ => K.val ^ s) (K.val ^ b)

/-- Map between spaces with isotropic scales. -/
abbrev IMap (s t : ℝ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.g.Drift ⊤ f x (fun _ => K.val ^ s) (K.val ^ (-t))

variable {s t u b d : ℝ} {x : ℋ E} {f : ℋ (E → F)}

theorem IMap.fixed (v : ℋ F) : IMap s t (fun _ => v) x := (.const v)

theorem IMap.pair {g : ℋ (E → G)} (hf : IMap s t f x) (hg : IMap s t g x) :
    IMap s t (fun y => (f y, g y)) x := hf.prodMk hg

theorem IMap.map (hf : IMap s t f x) (L : F →L[ℝ] G) :
    IMap s t (fun y => L (f y)) x := hf.clm L

theorem IMap.id : IMap s s (fun y => y) x := .kid x

theorem kdom (h : b ≤ d) : K.g.Dom (K.val ^ b) (K.val ^ d) :=
  ((K.pow_mag b).bd.mono h).dom

theorem IMap.pin (hf : IMap s t f x) (h : -t ≤ b) (hv : K.Bd b (f x)) :
    Pin s b f x := (hf.kmono h).ksym hv

theorem Pin.inc (hf : Pin s b f x) (h : b ≤ d) : Pin s d f x := hf.kmono h
theorem Pin.incCap (hf : Pin s b f x) (h : s ≤ t) : Pin t b f x := hf.kcost h

theorem Pin.bd (hf : Pin s b f x) : K.Bd b (f x) := hf.kval

theorem Pin.map (hf : Pin s b f x) (L : F →L[ℝ] G) :
    Pin s b (fun y => L (f y)) x := hf.clm L

theorem Pin.zero : Pin s b (fun _ => (0 : F)) x := Gauge.Sym.const .zero

theorem Pin.map₂ {g : ℋ (E → G)} (hf : Pin s b f x) (hg : Pin s d g x)
    (L : F →L[ℝ] G →L[ℝ] H) :
    Pin s (b+d) (fun y => L (f y) (g y)) x := hf.kbilinear hg L

theorem Pin.smul₀ {g : ℋ (E → ℝ)} (hg : Pin s 0 g x) (hf : Pin s b f x) :
    Pin s b (fun y => g y • f y) x := hg.ksmul₀ hf

variable [Axes F κ] [Fintype κ] {g : ℋ (F → G)}

theorem IMap.thenDo (hf : IMap s t f x) (hg : IMap t u g (f x)) :
    IMap s u (fun y => g (f y)) x := hf.kthenD hg

theorem IMap.pull (hf : IMap s t f x) (hg : Pin t b g (f x)) :
    Pin s b (fun y => g (f y)) x := hf.kthen hg

end

abbrev Table := Matrix IdS IdS ℂ

/-- Complexify a transport matrix. -/
def dye : Matrix IdS IdS ℝ →L[ℝ] Table :=
  Complex.ofRealAm.toLinearMap.mapMatrix.toContinuousLinearMap

/-- Matrix action. -/
def pushV : Table →L[ℝ] Ten ℂ →L[ℝ] Ten ℂ :=
  (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap

section

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {e b d : ℝ}

theorem Pin.mv {f : ℋ (E → Table)} {g : ℋ (E → Ten ℂ)}
    (hf : Pin e b f x) (hg : Pin e d g x) :
    Pin e (b+d) (fun y => f y *ᵥ g y) x :=
  hf.map₂ hg pushV

theorem IMap.cons {f : ℋ (E → ℝ)} {g : ℋ (E → X 3)}
    (hf : IMap e b f x) (hg : IMap e b g x) :
    IMap e b (fun y => X.cons (f y) (g y)) x :=
  (hf.pair hg).map (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap

variable {f : ℋ (E → X 4)}

theorem IMap.head (hf : IMap e b f x) :
    IMap e b (fun y => f y 0) x :=
  hf.map (ContinuousLinearMap.proj 0)

theorem IMap.tail (hf : IMap e b f x) :
    IMap e b (fun y => X.tail (f y)) x :=
  hf.map (X.tailL 3)

end

theorem IMap.congrPt {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s t : ℝ} {x y : ℋ E} {f : ℋ (E → F)}
    (hf : IMap s t f x) (h : Ev (x = y)) : IMap s t f y := by
  refine ⟨fun n hn => ?_, fun w hne hn hm => ?_⟩
  · evt [h, hf.uc n hn]; rwa [← h]
  · refine (hf.bound w hne hn hm).congr ?_
    evt [h]; rw [h]

/-! ## Propagation in a duct -/

variable [Epoch]

/-- Complexified generator. -/
def helm [Cur] (d : Duct) (q : X 4) : Table :=
  dye (d.gen .red frozenStar g0 q)

section

variable {d : ℋ Duct} (h : Duct.Delivery d frozenStar g0)
include h

theorem map_emb {q : ℋ (X 4)} {e : ℝ} (he : z ≤ e) (hq : Duct.Here d q) :
    IMap e e d.emb q :=
  ((h.clear.sound hq).cost he he).emb_drift le_rfl |>.cost (fun i => by
    simp only [Duct.cap, ite_self]
    exact .refl)

theorem map_back {x : ℋ (X 4)} {e : ℝ} (he : z ≤ e) (hx : Duct.Inside d x) :
    IMap e e d.back x :=
  IMap.congrPt (((h.clear.sound hx.here).cost he he).back_drift) hx.eq

omit h [Epoch] in
private theorem dye_mul (A B : Matrix IdS IdS ℝ) :
    dye (A*B) = dye A * dye B :=
  map_mul Complex.ofRealHom.mapMatrix A B

variable {s t : ℋ ℝ} {y : ℋ (X 3)}
  (hs : Duct.Here d (X.cons s y)) (ht : Duct.Here d (X.cons t y))
include hs ht

theorem sail_end_deriv :
    Ev (HasDerivAt (fun u => sailMap d s u y)
      (helm d (X.cons t y) * sailMap d s t y) t) := by
  evt [h.prop_deriv hs ht .red] with hd
  have h' := dye.hasFDerivAt.comp_hasDerivAt _ hd
  erw [dye_mul] at h'
  exact h'

theorem sail_start_deriv :
    Ev (HasDerivAt (fun u => sailMap d u t y)
      (-(sailMap d s t y * helm d (X.cons s y))) s) := by
  evt [h.prop_deriv_start hs ht .red] with hd
  have h' := dye.hasFDerivAt.comp_hasDerivAt _ hd
  erw [map_neg, dye_mul] at h'
  exact h'

variable [Ladder] (hr : K.Lo (-z) d.radius) (hf : Ev (s ≤ t+2))
include hr hf

/-- Symbol in both endpoints and label, with leading exponential weight. -/
theorem sail_sym :
    K.g.Sym ⊤ (fun p => sailMap d p.1 p.2.1 p.2.2) (s, t, y)
      (fun _ => K.val ^ z) (K.val ^ (2*z) * Real.exp (t-s)) := by
  refine ((h.prop_sym_all hs ht (by price only) le_rfl h.clear hr ⟨2, hf⟩ .red).clm dye).cost ?_
  rintro (_|_|_) <;> exact .refl

theorem sail_pin {e b : ℝ} (he : z ≤ e) (hefe : K.Bd b (Real.exp (t-s))) :
    Pin e (2*z+b) (fun p => sailMap d p.1 p.2.1 p.2.2) (s, t, y) :=
  ((sail_sym h hs ht hr hf).cost (fun _ => kdom he)).mono
    (((K.pow_mag _).bd.mul hefe).dom)

end

variable {s t : ℋ ℝ} {x : ℋ (X 4)} {y Y : ℋ (X 3)} {c : ℋ Cell} {p : ℋ Port}
  {n : ℋ ℤ} {e b : ℝ} {v : ℋ Entry} {u : ℋ Feed} {m : PlotKind}

section
omit [Epoch]

variable {A : ℋ Table} {w : ℋ (Ten ℂ)}

theorem bd_mv (ha : K.Bd e A) (hw : K.Bd b w) : K.Bd (e+b) (A *ᵥ w) := by
  apply Scale.Bd.of_dom
  simpa only [← kpow_add] using! ha.dom.bilinear hw.dom pushV

theorem negl_mv (ha : K.Bd e A) (hw : K.Negl w) : K.Negl (A *ᵥ w) := by
  intro d
  simpa using bd_mv ha (hw (-e + d))

theorem plot_mv {w : ℋ (ℝ → Ten ℂ)} (ha : K.Bd e A) (hw : K.Plot m w) :
    K.Plot m (fun t => A *ᵥ w t) :=
  Scale.Plot.bilin (.const ha.modt) hw pushV

end

section
variable [Ladder]

theorem a_z : a ≤ z := by price only
theorem z_eps : z ≤ eps0 := by price only
theorem pos_z : 0 < z := a_pos.trans_le a_z
theorem positive (he : z ≤ e) : 0 ≤ e := pos_z.le.trans he
theorem over_a (he : z ≤ e) : a ≤ e := a_z.trans he
theorem looseZ : 2*z ≤ 0.001 := by price only
end

variable [BeamOK]

theorem z_cap (he : BeamCap e) : z ≤ e := z_eps.trans he.1

theorem radius_z (hp : Ev (c.Has p)) : K.Lo (-z) (c.tube p).radius :=
  (duct_bounds hp).radius.mono (by price only [a_z, a_pos])

theorem Window.since (ht : Window c t) (hs : By c.lo s) (hc : Ev c.Ok) :
    K.Bd (duration c) (Real.exp (t-s)) := by
  have h₁ : K.Bd 0 (Real.exp (t - c.hi)) := ht.hi
  have h₂ : K.Bd 0 (Real.exp (c.lo - s)) := hs
  have h := (h₁.mul (duration_mag hc).bd).mul h₂
  simpa only [← Real.exp_add, sub_add_sub_cancel, zero_add, add_zero] using h

namespace HasCut

variable {r : ℋ RayCut} (h : HasCut c r)
include h

theorem radius : K.Lo (-z) r.tube.radius := by
  refine (radius_z h.port).congr ?_
  evt [h.tube] with he
  rw [he]

theorem gap : Ev (‖r.ref - r.time‖ < 1) := by
  evt [h.close, cut_small] with hc hs
  exact hc.trans_lt hs

theorem sail (he : z ≤ e) (hy : K.Bd (-0.998*a) y) :
    Pin e (2*z) (sailMap r.tube r.time r.ref) y := by
  have h₂ : Ev (r.time ≤ r.ref + 2) := by evt [h.gap]; price
  have hp := sail_pin h.delivery (h.here hy) (h.here_ref hy) h.radius h₂ he (By.pair h.gap).1
  rw [add_zero] at hp
  exact ((IMap.fixed r.time).pair ((IMap.fixed r.ref).pair IMap.id)).pull hp

theorem sail_back (hy : K.Bd (-0.998*a) y) :
    K.Bd (2*z) (sailMap r.tube r.ref r.time y) := by
  have h₂ : Ev (r.ref ≤ r.time + 2) := by evt [h.gap]; price
  have hp := sail_pin h.delivery (h.here_ref hy) (h.here hy) h.radius h₂ le_rfl (By.pair h.gap).2
  simpa using hp.bd

end HasCut

/-! ## Pointwise rules -/

abbrev Mem (q : ℋ Far.Charge) := Ev (q ∈ carrier.charges)
abbrev On (q : ℋ Far.Charge) (x : ℋ (X 4)) := K.Allowed carrier q x

variable {q r : ℋ Far.Charge}

theorem charge (hx : (view c).has x) : ChargeBounds c x :=
  SceneOK.charges (view_ok hx) _ hx

def offView (c : ℋ Cell) (q : ℋ Far.Charge) :=
  (view c).restrict fun x => ¬On q x

theorem off_reg (c : ℋ Cell) (q : ℋ Far.Charge) : (offView c q).Reg a :=
  reg_of_ball _ _ fun _ _ hx hd =>
    ⟨⟨view_ball hx.1 hd, fun h => hx.2 (allowed_ball h (by simpa using hd.neg))⟩, .refl⟩

section
omit [BeamOK]

theorem Mem.congr (hq : Mem q) (h : Ev (q = r)) : Mem r := by
  unfold Mem at *
  evt [hq, h]
  rwa [← h]

theorem On.congr (ho : On q x) (h : Ev (q = r)) : On r x := by
  refine ⟨Mem.congr ho.mem h, ho.radius.congr ?_, fun ε hε => ?_⟩
  · evt [h]; rw [h]
  · evt [h, ho.tight ε hε]; rwa [← h]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℋ (Far.Charge → X 4 → F)} {f g : ℋ (X 4 → F)}

theorem pin_at (D : View K (X 4)) (hu : D.bare.Env carrier e b u) (he : 0 ≤ e)
    (hq : Mem q) (hx : D.has x) : Pin e b (u q) x :=
  (hu.band q hq).bare_sym he x hx

theorem off_at (D : View K (X 4)) (hu : D.bare.Env carrier e b u)
    (hq : Mem q) (hx : D.has x) (ho : ¬On q x) : K.Negl (u q x) :=
  fun d => View.Bd.bare_val (d := D.restrict (fun x => ¬On q x))
    ((hu.support q hq).bd d) x ⟨hx, ho⟩

theorem env_pin (hu : (view c).Env carrier e b u) (he : 0 ≤ e)
    (hq : Mem q) (hx : (view c).has x) : Pin e b (u q) x :=
  pin_at (view c) hu he hq hx

theorem env_off (hu : (view c).Env carrier e b u)
    (hq : Mem q) (hx : (view c).has x) (ho : ¬On q x) : K.Negl (u q x) :=
  off_at (view c) hu hq hx ho

/-- Point test for `Env`; support only checked on values. -/
structure Point (q : ℋ Far.Charge) (e b : ℝ) (f : ℋ (X 4 → F)) (x : ℋ (X 4)) : Prop where
  pin : Pin e b f x
  off : ¬On q x → K.Negl (f x)

theorem Point.congr (hf : Point q e b f x) (h : Ev (g =ᶠ[nhds x] f)) :
    Point q e b g x :=
  ⟨hf.pin.congr h, fun ho => (hf.off ho).congr (by evt [h]; exact h.eq_of_nhds.symm)⟩

theorem Point.of_zero (h : Ev (f =ᶠ[nhds x] 0)) : Point q e b f x :=
  Point.congr ⟨Pin.zero, fun _ => .zero⟩ h

end

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ℋ (Far.Charge → X 4 → F)}

theorem point_env [FiniteDimensional ℝ F] (he : 0 ≤ e)
    (h : ∀ (q : ℋ Far.Charge), Mem q → ∀ x : ℋ (X 4), (view c).has x → Point q e b (u q) x) :
    (view c).Env carrier e b u := by
  have hb : ∀ q : ℋ Far.Charge, Mem q → (view c).Band 0 e b (u q) := by
    intro q hq
    exact (View.band_zero_bare (d := view c) he).mpr (fun x hx => (h q hq x hx).pin)
  refine ⟨hb, fun q hq => ?_⟩
  apply ((off_reg c q).mono (le_max_left _ e)).null
  · exact (((hb q hq).cap.mono (le_max_right _ _)).restrict View.restrict_sub)
  · exact fun d => (View.bd_bare (d := offView c q)).mpr fun x hx =>
      (h q hq x hx.1).off hx.2 d

end

/-! ## Causality of harmonic support -/

/-- True if slot takes input (not a newly-born beam in this interaction). -/
abbrev Loaded (c : ℋ Cell) (p : ℋ Port) := Ev (c.slot p ∈ c.inputs)

/-- At or after birth, modulo the beam width. -/
abbrev Woke (c : ℋ Cell) (p : ℋ Port) (t : ℋ ℝ) :=
  K.Bd (-a) (max 0 ((c.tube p).birth - t))

theorem loaded_woke (hp : Ev (c.Has p)) (hl : Loaded c p) (ht : Window c t) : Woke c p t := by
  refine Scale.Bd.zero.congr ?_
  evt [(duct_bounds hp).after hl, ht.during le_rfl] with hb ht
  price only [hb, ht.1, cut_pos]

theorem not_woke (hp : Ev (c.Has p)) (hl : ¬Loaded c p) (ht : Ev (t ≤ c.lo)) :
    ¬Woke c p t := by
  have hv : Ev (c.leg = none ∧ c.vertex = p.birth) := by
    evt [hp, Ev.not_iff.mpr hl, cellNet] with hp hn hcell
    simpa [hp.slot_input] using hn
  intro hb
  have hi := hb.ev_lt cut_mag.lo (by price only [a_pos])
  have : Ev False := by
    evt [hv, (duct_bounds hp).birth_new hv, ht, hi] with hv he ht hi
    rw [(int_ends hv.1).1] at ht
    price [cut_pos]
  exact this.exists.choose_spec

/-- Woke at an intermediate time implies woke at t. Works even for
t before `lo` (backward evolution): a new slot cannot be awake
anywhere on this interval, while propagating slots are always awake. -/
theorem woke_forward (hp : Ev (c.Has p)) (ht : Window c t)
    (hs : Ev (s ∈ Set.uIcc c.lo t)) (hw : Woke c p s) : Woke c p t := by
  by_cases hl : Loaded c p
  · exact loaded_woke hp hl ht
  by_cases he : Ev (s ≤ t)
  · refine Scale.Bd.of_dom ((Gauge.Dom.of_le ?_).trans hw.dom)
    evt [he]; price
  have hle : Ev (s ≤ c.lo) := by
    evt [hs, Ev.not_iff.mpr he]
    rcases Set.mem_uIcc.mp hs with hs|hs <;> price
  exact (not_woke hp hl hle hw).elim

theorem harmonic_at (hp : Ev (c.Has p)) (hx : (view c).has x)
    (he : Ev ((c.tube p).back x = X.cons t y)) :
    On (.harm p n) x ↔ Tone n ∧ K.Bd (-a) y ∧ Woke c p t := by
  rw [On, (charge hx).harmonic, and_iff_right hp]
  have hy : Ev ((c.tube p).labels x = y) := by
    evt [he]; rw [Duct.labels, he, X.tail_cons]
  have hb : Ev (max 0 ((c.tube p).birth - (c.tube p).time x) = max 0 ((c.tube p).birth - t)) := by
    evt [he]; rw [Duct.time, he, X.cons_zero]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h => h.congr hy, fun h => h.congr (hy.mono Eq.symm)⟩
    ⟨fun h => h.congr hb, fun h => h.congr (hb.mono Eq.symm)⟩)

theorem map_toLocal {v : ℋ Vertex} (hp : Ev (board.AtVertex v p)) :
    IMap e (e-a) (toLocal p v) y := by
  unfold IMap
  rw [neg_sub]
  exact toLocal_drift hp _ _

theorem map_fromLocal {v : ℋ Vertex} (hp : Ev (board.AtVertex v p)) :
    IMap (e-a) e (fromLocal p v) Y := by
  simpa only [show -a-(e-a) = -e by ring] using fromLocal_drift hp Y (e-a)

theorem opening_a (hy : K.Bd (-a) y) : Opening y :=
  opening (by price only [a_pos]) hy

theorem belt_far' (hy : ¬Opening y) : Ev (rayBelt =ᶠ[nhds y] 0) :=
  belt_zero (fun h => hy (opening (by price only [a_pos]) h))

theorem belt_pin (he : z ≤ e) (y : ℋ (X 3)) : Pin e 0 rayBelt y := by
  have h : Pin a 0 rayBelt y := by
    unfold Pin
    simp only [Real.rpow_zero]
    exact belt_sym y
  exact h.incCap (over_a he)

theorem belt_bd (y : ℋ (X 3)) : K.Bd 0 (rayBelt y) := (belt_pin le_rfl y).bd

/-! ## Reading -/

/-- Unpacking to physical labels. -/
def labelOf [Cur] (r : RayCut) : X 3 → X 3 := fromLocal r.port r.vertex

/-- Asking for a harmonic among the charges, and reading within aperture. -/
structure Reading (r : ℋ RayCut) (n : ℋ ℤ) (Y : ℋ (X 3)) : Prop where
  mem : Mem (.harm r.port n)
  op : Opening (labelOf r Y)

namespace HasCut

variable {r : ℋ RayCut} (h : HasCut c r)
include h

theorem at_view (hy : Opening (labelOf r Y)) : (view c).has (r.point Y) :=
  (h.near' hy).view h.port

theorem back_point (hy : Opening (labelOf r Y)) :
    Ev ((c.tube r.port).back (r.point Y) = X.cons r.time (labelOf r Y)) := by
  evt [(h.delivery.clear.sound (h.here hy.bd')).back_eq, h.tube] with he ht
  rw [← ht]
  exact he

theorem on_point (hy : Opening (labelOf r Y)) :
    On (.harm r.port n) (r.point Y) ↔
      Tone n ∧ K.Bd 0 Y ∧ Woke c r.port r.time := by
  rw [harmonic_at h.port (h.at_view hy) (h.back_point hy)]
  refine and_congr Iff.rfl (and_congr ⟨fun hh => ?_, h.from_bd⟩ Iff.rfl)
  have hb := toLocal_bd h.vertex le_rfl hh
  rw [neg_add_cancel] at hb
  refine hb.congr ?_
  evt [to_from h.vertex] with he
  exact he _

omit h [BeamOK] in
theorem readEq (hr : Reading r n Y) :
    Ev (∀ v W, r.grab v n W =
      rayBelt (labelOf r W) •
        (sailMap r.tube r.time r.ref (labelOf r W) *ᵥ v (.harm r.port n) (r.point W))) := by
  evt [hr.mem] with hm
  intro v W
  rw [RayCut.grab, ite_eq_left hm]
  rfl

/-- Grab is locally zero otherwise (cutoff supported well inside aperture). -/
theorem shut (hr : ¬Reading r n Y) :
    Ev (∀ v, r.grab v n =ᶠ[nhds Y] 0) := by
  by_cases hm : Mem (.harm r.port n)
  · have hb : ¬Opening (labelOf r Y) := fun ho => hr ⟨hm, ho⟩
    evt [hm, belt_far' hb, (map_fromLocal (e := z) (Y := Y) h.vertex).uc 0 le_top] with hm hb hc
    intro v
    filter_upwards [hc.continuousAt.eventually hb] with W hw
    simp only [RayCut.grab, ite_eq_left hm, hw, Pi.zero_apply, zero_smul]
  evt [Ev.not_iff.mpr hm] with hm
  intro v
  refine Eventually.of_forall fun W => ?_
  simp only [RayCut.grab, ite_eq_right hm, Pi.zero_apply]

/-- Where the grab operation can sample. -/
abbrev Samples (r : ℋ RayCut) (D : View K (X 4)) :=
  ∀ {Y : ℋ (X 3)}, Opening (labelOf r Y) → D.has (r.point Y)

theorem samples : Samples r (view c) := fun hy => h.at_view hy

theorem grab_pin {D : View K (X 4)} (hd : Samples r D) (he : z ≤ e)
    (hv : D.bare.Env carrier e b v) :
    Pin (e-a) (2*z+b) (r.grab v n) Y := by
  by_cases hr : Reading r n Y
  · have hl : IMap (e-a) e (labelOf r) Y := map_fromLocal h.vertex
    have hp : IMap (e-a) e r.point Y :=
      ((IMap.fixed r.time).cons hl).thenDo (map_emb h.delivery he (h.here hr.op.bd'))
    refine ((hl.pull (belt_pin he _)).smul₀
      ((hl.pull (h.sail he hr.op.bd')).mv
        (hp.pull (pin_at D hv (positive he) hr.mem (hd hr.op))))).congr ?_
    evt [readEq hr] with heq
    exact Eventually.of_forall (heq v)
  exact Pin.zero.congr (by evt [h.shut hr] with hh; exact hh v)

theorem grab_val (hd : Reading r n Y → K.Bd b (v (.harm r.port n) (r.point Y))) :
    K.Bd (2*z+b) (r.grab v n Y) := by
  by_cases hr : Reading r n Y
  · have hb := (belt_bd (labelOf r Y)).smul
      (bd_mv (h.sail le_rfl hr.op.bd').bd (hd hr))
    rw [zero_add] at hb
    refine hb.congr ?_
    evt [readEq hr] with he
    exact (he v Y).symm
  refine Scale.Bd.zero.congr ?_
  evt [h.shut hr] with hh
  exact (hh v).eq_of_nhds.symm

theorem grab_negl (hd : Reading r n Y → K.Negl (v (.harm r.port n) (r.point Y))) :
    K.Negl (r.grab v n Y) := by
  intro b
  simpa using h.grab_val (fun hr => hd hr (-(2*z)+b))

theorem grab_off {D : View K (X 4)} (hd : Samples r D) (hv : D.bare.Env carrier e b v)
    (hn : ¬ (Tone n ∧ K.Bd 0 Y ∧ Woke c r.port r.time)) :
    K.Negl (r.grab v n Y) :=
  h.grab_negl fun hr =>
    off_at D hv hr.mem (hd hr.op) (fun ho => hn ((h.on_point hr.op).mp ho))

/-- Read out a displacement from a wave. The label cap is lowered
because we work in width units; exponent loss covers the short propagation. -/
theorem safe {D : View K (X 4)} (hd : Samples r D) (he : z ≤ e)
    (hv : D.bare.Env carrier e b v) :
    Safe (e-a) (-b-0.001) (r.grab v) := by
  refine ⟨fun n => ?_, fun _ hn _ => h.grab_off hd hv (fun H => hn H.1)⟩
  apply Scale.rapid_of_compact
  · apply (View.band_zero_bare (d := .all K _) (sub_nonneg.mpr (over_a he))).mpr
    intro Y _
    exact (h.grab_pin hd he hv).inc (by price only [looseZ])
  · exact fun _ hy => h.grab_off hd hv (fun H => hy H.2.1)
  · intro Y hy
    have hr : ¬Reading r n Y := by
      intro hr
      have hb := toLocal_bd h.vertex (by price only [a_pos]) hr.op.bd'
      exact hy (hb.modt.congr (by evt [to_from h.vertex] with heq; exact heq Y))
    evt [h.shut hr] with hh
    exact (hh v).eq_of_nhds

theorem plots {v : ℋ (ℝ → Entry)} (hv : EntryPlots (view c) m v) :
    K.TrPlots m (fun t => r.grab (v t)) := by
  intro n Y
  by_cases hr : Reading r n Y
  · refine (Scale.Plot.smul (.const (belt_bd (labelOf r Y)).modt)
      (plot_mv (h.sail le_rfl hr.op.bd').bd (hv _ hr.mem _ (h.at_view hr.op)))).congr ?_
    intro t _
    evt [readEq hr] with he
    exact (he (v t) Y).symm
  refine Scale.Plot.zero.congr ?_
  intro t _
  evt [h.shut hr] with hh
  exact (hh (v t)).eq_of_nhds.symm

end HasCut

omit [BeamOK] in
theorem grab_linear [Cur] (r : RayCut) : IsLinearMap ℂ r.grab := by
  constructor
  · intro u v
    funext n Y
    simp only [RayCut.grab, Pi.add_apply]
    split
    · rw [Matrix.mulVec_add, smul_add]
    · rw [add_zero]
  · intro s v
    funext n Y
    simp only [RayCut.grab, Pi.smul_apply]
    split
    · rw [Matrix.mulVec_smul, smul_comm]
    · rw [smul_zero]

omit [BeamOK] in
theorem grab_high [Cur] (r : RayCut) (v : Entry) : r.grab v.high = r.grab v := by
  funext n Y
  simp [RayCut.grab, Entry.high]

omit [BeamOK] in
theorem sail_star [Cur] (d : Duct) (s t : ℝ) (y : X 3) (v : Ten ℂ) :
    sailMap d s t y *ᵥ star v = star (sailMap d s t y *ᵥ v) := by
  funext i
  simp [Matrix.mulVec, dotProduct, sailMap]

theorem flipMem : Mem q → Mem q.flip := fun h =>
  ((view_carrier default).flip q h).mono (fun hh => hh.1)

theorem mem_neg (h : Mem (.harm p n)) : Mem (.harm p (-n)) := flipMem h

theorem grab_flip (r : ℋ RayCut) :
    Ev (∀ v : Entry, r.grab v.flip = HTrace.flip (r.grab v)) := by
  have he : Ev (∀ n : ℤ, Far.Charge.harm r.port n ∈ carrier.charges ↔
      Far.Charge.harm r.port (-n) ∈ carrier.charges) := by
    apply Ev.forall_iff.mpr
    intro n
    rw [Ev.iff_iff]
    exact ⟨mem_neg, fun h => by simpa only [neg_neg] using mem_neg h⟩
  evt [he]
  intro v
  funext n Y
  change _ = star (r.grab v (-n) Y)
  rw [RayCut.grab, RayCut.grab]
  by_cases hm : Far.Charge.harm r.port n ∈ carrier.charges
  · simp only [ite_eq_left hm, ite_eq_left ((he n).mp hm), star_smul, star_trivial,
      ← sail_star]
    rfl
  · rw [ite_eq_right hm, ite_eq_right (mt (he n).mpr hm), star_zero]

theorem HasCut.isReal {r : ℋ RayCut} (h : HasCut c r)
    {D : View K (X 4)} (hs : HasCut.Samples r D) (hv : EntryReal D.bare v) :
    K.TrReal (r.grab v) := by
  intro n Y
  have hd : K.Negl (r.grab (v - v.flip) n Y) :=
    h.grab_negl fun hr b => ((hv _ hr.mem).bd b).bare_val _ (hs hr.op)
  refine hd.congr ?_
  evt [grab_flip r] with he
  rw [(grab_linear r).map_sub, he]

/-! ## Translation -/

section
omit [BeamOK]
variable [Cur]

/-- Translation vector for i epochs. -/
def stamp (i : ℤ) : X 4 := X.cons (mark i) 0

/-- Read on a translate by i epochs. -/
def readLater (i : ℤ) (v : Entry) : Entry := fun q x => v q (x + stamp i)

/-- Periodicity of metric and frozen settings. -/
structure NominalPeriod (i : ℤ) : Prop where
  g (x : X 4) : g0 (x + stamp i) = g0 x
  a (x : X 4) : frozenStar.a (x + stamp i) = frozenStar.a x
  f (x : X 4) : frozenStar.f (x + stamp i) = frozenStar.f x

/-- Shift a cut by i epochs. -/
def later (r : RayCut) (i : ℤ) : RayCut :=
  { r with birth := r.birth + i
           time := r.time + mark i
           ref := r.ref + mark i }

variable (r : RayCut) (i : ℤ)

theorem later_tube : (later r i).tube = r.tube.shift (mark i) :=
  duct_add_mark r.port r.birth i

theorem later_point (Y : X 3) : (later r i).point Y = r.point Y + stamp i := by
  rw [RayCut.point, RayCut.point, later_tube]
  rw [stamp, ← Duct.shift_emb, ← X.cons_add, add_zero]; rfl

variable {i} (h : NominalPeriod i)
include h

theorem NominalPeriod.sail (d : Duct) (u v : ℝ) (y : X 3) :
    sailMap (d.shift (mark i)) (u+mark i) (v+mark i) y = sailMap d u v y := by
  unfold sailMap
  rw [d.prop_shift h.g h.a]

theorem later_grab (v : Entry) : (later r i).grab v = r.grab (readLater i v) := by
  funext n Y
  simp only [RayCut.grab, later_point, later_tube]
  simp only [later, h.sail]
  rfl

omit h
variable (i)

theorem later_in (c : Cell) (p : Port) :
    later (c.inCut p) i = (c.shift i).inCut p := by
  simp only [later, inCut, birthEp_shift, lo_shift, center_shift]; rfl

theorem later_out (c : Cell) (p : Port) :
    later (c.outCut p) i = (c.shift i).outCut p := by
  classical
  simp only [outCut, next_shift, center_shift, birthEp_shift, hi_shift,
    show (c.shift i).Exits = c.Exits from rfl]
  split <;> rfl

end

theorem nominalPeriod (i : ℋ ℤ) : Ev (NominalPeriod i) := /-impl-/ by
  have := BeamOK.book
  evt [LowBook.periodic, BeamOK.fir.now] with hg h
  exact ⟨hg.int_mul i, h.periodic_a.int_mul i, h.periodic_f.int_mul i⟩

theorem HasCut.point_by {r : ℋ RayCut} (h : HasCut c r)
    (hy : Opening (labelOf r Y)) :
    By (r.point Y 0) r.time := by
  have hb := clock_small h.port (view_inside (h.at_view hy) h.port)
  apply By.of_bdd 1
  evt [hb, h.back_point hy] with hb he
  rw [Duct.time, he, X.cons_zero] at hb
  price

/-- Periodicity compared up to time τ gives periodicity of traces on such cuts. -/
theorem HasCut.sync {r : ℋ RayCut} (h : HasCut c r)
    {τ : RefTime} {v' : ℋ Entry} (hv : EntrySync (view c) τ v v') (ht : τ.has r.time) :
    K.TrSimilar (r.grab v) ((later r τ.epochs).grab v') := by
  intro n Y
  have hd : K.Negl (r.grab (v - readLater τ.epochs v') n Y) :=
    h.grab_negl fun hr => hv _ hr.mem _ (h.at_view hr.op) ((h.point_by hr.op).has ht)
  refine hd.congr ?_
  evt [nominalPeriod τ.epochs] with hp
  rw [(grab_linear r).map_sub, later_grab _ hp]

variable {i : ℋ Addr}

theorem slot_has (hc : Ev c.Ok) (hi : Ev (i ∈ c.slots)) :
    Ev (c.Has (c.port i)) := by
  evt [hc, hi, cellNet]; exact hc.has hi

theorem grab_new (hp : Ev (c.Has p)) {D : View K (X 4)} (hd : HasCut.Samples (c.inCut p) D)
    (hv : D.bare.Env carrier e b v) (hl : ¬Loaded c p) :
    K.TrVanish ((c.inCut p).grab v) :=
  fun _ _ => (has_inCut hp).grab_off hd hv fun ho => not_woke hp hl (Ev.all le_rfl) ho.2.2

theorem out_sync (hp : Ev (c.Has p))
    {τ : RefTime} {v' : ℋ Entry} (hv : EntrySync (view c) τ v v') (ht : τ.has (mark c.outEp)) :
    K.TrSimilar ((c.outCut p).grab v) (((c.shift τ.epochs).outCut p).grab v') := by
  have hl : By (c.outCut p).time (mark c.outEp) := by
    refine (SceneOK.bounds (ok_of_has hp)).hi_epoch.bd.congr ?_
    evt []
    rw [(outCut_eqs c p).2.2]
  simp only [← later_out]
  exact (has_outCut hp).sync hv (hl.has ht)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
