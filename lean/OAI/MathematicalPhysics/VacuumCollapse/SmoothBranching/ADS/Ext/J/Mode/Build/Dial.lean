module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeLight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Plane inversion at different scales

Part of the hard slot construction, for junction and emission stations (ADS
jfabric, jbelt, janchor, demit). We often estimate solutions at a **balanced**
dilation, where axial frequency matches the broad angular scale. This file
gives exact scaling of slots, some resulting plane estimates and tools
for perturbing the plane inverse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]

/-! ## Passes and solution algebra -/

/-- Symmetric tensor in a window. -/
structure Tile (P R : ℝ) (l : Label) (f : MF) : Prop where
  w : Window P R l f
  sym : SymF f

/-- A solution within the window. -/
structure Plays (G : Rest) (P R : ℝ) (l : Label) (Y f : MF) (a : KC)
    (u : MF) (s : KC) : Prop extends G.Solution l Y f a u s where
  w : Window P R l u

/-- A pass at a valid rest. -/
structure Route (G : Rest) (P R : ℝ) (l : Label) (Y : MF) (c : ℝ) : Prop
    extends G.Pass l Y (Window P R l) c where
  valid : G.Valid

variable {P R c : ℝ} {l : Label} {Y f u : MF} {a s : KC} {G : Rest}
variable {v g : MF} {b t : KC}

namespace Tile

theorem zero : Tile P R l 0 := ⟨.zero, .zero⟩

theorem add (h : Tile P R l f) (k : Tile P R l g) : Tile P R l (f + g) :=
  ⟨h.w.add k.w, h.sym.add k.sym⟩

theorem sub (h : Tile P R l f) (k : Tile P R l g) : Tile P R l (f - g) :=
  ⟨h.w.sub k.w, h.sym.sub k.sym⟩

theorem smul (h : Tile P R l f) (b : KC) : Tile P R l (b • f) :=
  ⟨h.w.const_smul _, h.sym.const_smul _⟩

theorem reg (h : Tile P R l f) : Reg f := h.w.reg

theorem some_price (h : Tile P R l f) (a : KC) : ∃ p, Price p f ∧ Price p a :=
  let ⟨p,hp⟩ := h.w.exists_price
  let ⟨q,hq⟩ := exists_price a
  ⟨min p q, hp.mono (min_le_left ..), hq.mono (min_le_right ..)⟩

end Tile

namespace Plays

theorem mk' (hw : Window P R l u) (hl : Light u)
    (eqn : keepOff 1 (G.L u + f) = s • Y) (obs : listen Y u = a)
    (noSlot : Y = 0 → s = 0) : Plays G P R l Y f a u s :=
  ⟨⟨hw.toProfile, hl, eqn, obs, noSlot⟩, hw⟩

theorem tile (h : Plays G P R l Y f a u s) : Tile P R l u :=
  ⟨h.w, h.light.sym⟩

theorem sub (h : Plays G P R l Y f a u s) (k : Plays G P R l Y g b v t)
    (hG : G.Valid) : Plays G P R l Y (f-g) (a-b) (u-v) (s-t) := by
  refine mk' (h.w.sub k.w) (h.light.sub k.light) ?_
    (by rw [listen_sub_right, h.obs, k.obs])
    (fun e => sub_eq_zero.mpr ((h.noSlot e).trans (k.noSlot e).symm))
  rw [hG.field.L_sub h.w.reg k.w.reg, sub_add_sub_comm, keepOff_sub,
    h.eqn, k.eqn, sub_smul]

/-- Move operator discrepancy to the source. -/
theorem move (h : Plays G P R l Y f a u s) {H : Rest}
    (e : H.L u + g = G.L u + f) : Plays H P R l Y g a u s :=
  mk' h.w h.light (by rw [e, h.eqn]) h.obs h.noSlot

end Plays

namespace Route

variable (r : Route G P R l Y c)
include r

theorem ans (hf : Tile P R l f) (ha : Y = 0 → a = 0) :
    Plays G P R l Y f a (G.answer Y f a).1 (G.answer Y f a).2 :=
  ⟨(r.solves hf.w hf.sym ha).toSolution, r.maps hf.w hf.sym ha⟩

theorem quote (h : Plays G P R l Y f a u s)
    (hf : Tile P R l f) {p} (pf : Price p f) (pa : Price p a) :
    Price (p-c) (u,s) :=
  r.valid.field.price_solution r.toPass h.toSolution h.w hf.w hf.sym pf pa

theorem identify (h : Plays G P R l Y f a u s) (hf : Tile P R l f) :
    G.answer Y f a = (u,s) :=
  r.valid.field.answer_solution r.toPass h.toSolution h.w hf.w.toProfile

theorem colClean (ne : Y ≠ 0) :
    G.Clean l Y 0 1 (G.answer Y 0 1).1 (G.answer Y 0 1).2 :=
  r.solves .zero .zero fun e => (ne e).elim

theorem impedance (ne : Y ≠ 0) :
    (G.answer Y 0 1).2 = (G.impedance Y : KC) :=
  r.valid.field.col_impedance (r.colClean ne)

theorem col (ne : Y ≠ 0) :
    Plays G P R l Y 0 1 (G.answer Y 0 1).1 (G.impedance Y : KC) := by
  rw [← r.impedance ne]
  exact r.ans .zero fun e => (ne e).elim

theorem mono {d} (h : c ≤ d) : Route G P R l Y d where
  slot := r.slot
  slot_light := r.slot_light
  solves := r.solves
  maps := r.maps
  price _ _ _ hf sf ha pf pa := (r.price hf sf ha pf pa).mono (by karith [h])
  valid := r.valid

omit r

/-- Solvability within the window suffices: the solutions are automatically clean. -/
theorem of_exists (valid : G.Valid) (slot : Window P R l Y) (hl : Light Y)
    (solve : ∀ {f a}, Tile P R l f → (Y = 0 → a = 0) →
      ∀ {p}, Price p f → Price p a →
        ∃ u s, Plays G P R l Y f a u s ∧ Price (p-c) (u,s)) :
    Route G P R l Y c := by
  have raw {f a} (hf : Tile P R l f) (ha : Y = 0 → a = 0) :
      ∃ u s, Plays G P R l Y f a u s :=
    let ⟨_, pf, pa⟩ := hf.some_price a
    let ⟨_, _, h, _⟩ := solve hf ha pf pa
    ⟨_, _, h⟩
  have clean {f a u s} (hf : Tile P R l f) (h : Plays G P R l Y f a u s) :
      G.Clean l Y f a u s := by
    obtain ⟨_,_,k⟩ := raw h.tile fun _ => rfl
    exact ⟨h.toSolution, slot.toProfile, hf.w.toProfile, _, _, k.toSolution⟩
  refine ⟨⟨slot, hl, ?_, ?_, ?_⟩, valid⟩
  · intro f a hf sf ha
    obtain ⟨_,_,h⟩ := raw ⟨hf,sf⟩ ha
    have k := clean ⟨hf,sf⟩ h
    rw [valid.field.answer_of_clean k]
    exact k
  · intro f a hf sf ha
    obtain ⟨_,_,h⟩ := raw ⟨hf,sf⟩ ha
    rw [valid.field.answer_of_clean (clean ⟨hf,sf⟩ h)]
    exact h.w
  · intro f a p hf sf ha pf pa
    obtain ⟨_,_,h,pr⟩ := solve ⟨hf,sf⟩ ha pf pa
    rw [valid.field.answer_of_clean (clean ⟨hf,sf⟩ h)]
    exact pr

end Route

/-! ## Dilating a slot -/

theorem cast_smul {A : Type} [AddCommGroup A] [Module KC A]
    [Module K A] [IsScalarTower K KC A] (c : K) (x : A) :
    (c : KC) • x = c • x :=
  IsScalarTower.algebraMap_smul KC c x

theorem listen_smul_K (c : K) (Y u : MF) :
    listen (c • Y) u = c • listen Y u := by
  rw [← cast_smul, listen_smul_left, KC.conj_ofK, KC.smul_def]

variable {d : K}

theorem pen_back (hd : d ≠ 0) (f : MF) :
    penDen d⁻¹ (penDen d f) = f := by
  rw [← penDen_mul, mul_inv_cancel₀ hd, penDen_one]

theorem lab_back (hd : d ≠ 0) (l : Label) :
    (l.pen d).pen d⁻¹ = l := by
  simp only [Label.pen, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, one_mul]

theorem unscale_den (hd : d ≠ 0) (hf : Window P R (l.pen d) f) :
    Window P R l (penDen d⁻¹ f) :=
  lab_back hd l ▸ hf.penDen (inv_ne_zero hd)

theorem unscale_field (hd : d ≠ 0) (hu : Window P R (l.pen d) u) :
    Window P R l (penF d⁻¹ u) :=
  lab_back hd l ▸ hu.penF (inv_ne_zero hd)

theorem unscale_L (hd : d ≠ 0) (h : (G.pen d).Valid) (hu : Reg u) (su : SymF u) :
    G.L (penF d⁻¹ u) = penDen d⁻¹ ((G.pen d).L u) := by
  have k := h.field.L_pen (inv_ne_zero hd) hu su
  rwa [← Rest.pen_mul, mul_inv_cancel₀ hd, Rest.pen_one] at k

theorem Tile.penDen (hd : d ≠ 0) (h : Tile P R l f) :
    Tile P R (l.pen d) (penDen d f) :=
  ⟨h.w.penDen hd, h.sym.penDen _⟩

def lever (d : K) : K := d^2 / K.sqrt |d|

def readout (d : K) : K := (lever d)⁻¹ * |d|

/-- Relation of slot before and after dilation by d. It contains
a factor d² from screen density scaling, divided by the oscillator
unitarization √|d|. -/
structure Dial (d : K) (Y Y' : MF) : Prop where
  ne : d ≠ 0
  scale : penDen d Y = lever d • Y'

variable {Y' : MF}

namespace Dial

variable (k : Dial d Y Y')

theorem vacant (hd : d ≠ 0) : Dial d 0 0 :=
  ⟨hd, by rw [penDen_zero, smul_zero]⟩

include k

theorem lever_ne : lever d ≠ 0 :=
  div_ne_zero (pow_ne_zero _ k.ne) (K.sqrt_pos.mpr (abs_pos.mpr k.ne)).ne'

theorem slot : Y = penDen d⁻¹ (lever d • Y') := by
  rw [← k.scale, pen_back k.ne]

theorem slot' : Y' = (lever d)⁻¹ • penDen d Y := by
  rw [k.scale, inv_smul_smul₀ k.lever_ne]

theorem compatible (ha : Y = 0 → a = 0) (h : Y' = 0) :
    readout d • a = 0 := by
  rw [ha (by rw [k.slot, h, smul_zero, penDen_zero]), smul_zero]

theorem unscale (hG : (G.pen d).Valid) (hy : Profile (l.pen d) Y')
    (h : Plays (G.pen d) P R (l.pen d) Y' (penDen d f) (readout d • a) u s) :
    Plays G P R l Y f a (penF d⁻¹ u) ((lever d)⁻¹ • s) := by
  refine Plays.mk' (unscale_field k.ne h.w) (h.light.penF _) ?_ ?_ ?_
  · rw [unscale_L k.ne hG h.profile.reg h.light.sym, ← pen_back k.ne f, ← penDen_add,
      ← penDen_keepOff, h.eqn, k.slot', smul_comm s, ← smul_assoc, penDen_smul,
      pen_back k.ne]
  · rw [k.slot, listen_pen (inv_ne_zero k.ne) (hy.const_smul _) h.profile,
      listen_smul_K, h.obs, readout, mul_smul, smul_inv_smul₀ k.lever_ne,
      abs_inv, inv_smul_smul₀ (abs_ne_zero.mpr k.ne)]
  · intro e
    rw [h.noSlot (by rw [k.slot', e, penDen_zero, smul_zero]), smul_zero]

/-- Given passes at both scales, identify the answers exactly. -/
theorem answer {c' : ℝ} (r : Route G P R l Y c)
    (r' : Route (G.pen d) P R (l.pen d) Y' c')
    (hf : Tile P R l f) (ha : Y = 0 → a = 0) :
    G.answer Y f a =
    let z := (G.pen d).answer Y' (penDen d f) (readout d • a)
    (penF d⁻¹ z.1, (lever d)⁻¹ • z.2) :=
  r.identify (k.unscale r'.valid r'.slot.toProfile (r'.ans (hf.penDen k.ne) (k.compatible ha))) hf

end Dial

/-! ## Costs -/

/-- Scale in a window of angular width cost R, dilation cost up to R/2. -/
structure Cost (R : ℝ) (d : K) : Prop where
  nonneg : 0 ≤ R
  witness : ∃ e : ℝ, 0 ≤ e ∧ 2*e ≤ R ∧ ExactPrice (-e) d

namespace Cost

variable (k : Cost R d)
include k

theorem ne : d ≠ 0 :=
  let ⟨_,_,_,e⟩ := k.witness
  e.ne_zero

theorem readout_price : Price 0 (readout d) := by
  obtain ⟨_,he,_,e⟩ := k.witness
  unfold readout lever
  zprice [e, he, abs_nonneg d]

theorem lever_inv_price : Price 0 (lever d)⁻¹ := by
  obtain ⟨_,he,_,e⟩ := k.witness
  unfold lever
  zprice [e, he, abs_nonneg d]

omit k in
private theorem weight {e : ℝ} (he : 0 ≤ e) (h : ExactPrice (-e) d) (i) :
    Price (-(2*e)) (dilWeight d i) ∧ Low 0 (dilWeight d i) := by
  fin_cases i <;> simp [dilWeight] <;> zprice [he, h]

omit k in
private theorem weight_inv {e : ℝ} (he : 0 ≤ e) (h : ExactPrice (-e) d) (i) :
    Price 0 (dilWeight d⁻¹ i) ∧ Low (2*e) (dilWeight d⁻¹ i) := by
  fin_cases i <;> simp [dilWeight] <;> zprice [he, h]

theorem source {p} (h : Price p f) :
    Price (p-2*R) (penDen d f) := by
  obtain ⟨_,he,hr,e⟩ := k.witness
  intro X i j
  rw [penDen_apply]
  have hi := (weight he e i).2
  have hj := (weight he e j).2
  have hc : Price (-(2*R)) (d^4 / (dilWeight d i * dilWeight d j)) := by
    zprice [hi,hj,e,hr]
  exact (hc.smul ((h.apply _).entry i j)).mono (by karith)

theorem den {p} (h : Price p f) :
    Price p (penDen d⁻¹ f) := by
  obtain ⟨_,he,_,e⟩ := k.witness
  intro X i j
  rw [penDen_apply]
  have hc : Price 0 ((d⁻¹)^4 / (dilWeight d⁻¹ i * dilWeight d⁻¹ j)) := by
    zprice [(weight_inv he e i).2, (weight_inv he e j).2, e]
  exact (hc.smul ((h.apply _).entry i j)).mono (by karith)

theorem field {p} (h : Price p f) :
    Price (p-R) (penF d⁻¹ f) := by
  obtain ⟨_,he,hr,e⟩ := k.witness
  intro X i j
  rw [penF_apply]
  have hc : Price (-R) (dilWeight d⁻¹ i * dilWeight d⁻¹ j / (d⁻¹)^2) := by
    zprice [(weight_inv he e i).1, (weight_inv he e j).1, e, hr]
  exact (hc.smul ((h.apply _).entry i j)).mono (by karith)

end Cost

/-- A pass transfers back with extra cost 3R. -/
theorem Dial.route (k : Dial d Y Y') (k' : Cost R d) (hG : G.Valid)
    (r : Route (G.pen d) P R (l.pen d) Y' c) :
    Route G P R l Y (c+3*R) := by
  refine Route.of_exists hG
    (k.slot.symm ▸ unscale_den k.ne (r.slot.const_smul _))
    (k.slot.symm ▸ (r.slot_light.const_smul _).penDen _)
    (fun hf ha _ pf pa => ?_)
  have hw := hf.penDen k.ne
  have he := k.compatible ha
  refine ⟨_, _, k.unscale r.valid r.slot.toProfile (r.ans hw he), ?_⟩
  have pr := r.price hw.w hw.sym he (k'.source pf)
    ((k'.readout_price.smul pa).mono (by karith [k'.nonneg]))
  exact ((k'.field pr.fst).mono (by karith)).pair
    ((k'.lever_inv_price.smul pr.snd).mono (by karith [k'.nonneg]))

/-! ## Scaling of oscillator pins -/

variable {p : Plane} {w : ℝ}

def shrink (d : K) (n : Note) : Note :=
  ((n.lab.pen d).1, n.2)

theorem shrink_pos_basis (hd : 0 < d) (n : Note) (X) :
    p.basis (shrink d n) X = K.sqrt d • p.basis n (dil d X) := by
  have hp : d * (shrink d n).pitch = n.pitch := by
    change d * (d*n.b / (d^2 * n.q)) = n.b / n.q
    rw [← mul_div_assoc, ← mul_assoc, ← pow_two,
      mul_div_mul_left _ _ (pow_ne_zero _ hd.ne')]
  have h3 : dil d X 3 = X 3 := one_mul _
  have h2 : dil d X 2 = d * X 2 := rfl
  have hq : K.sqrt |(shrink d n).q| = d * K.sqrt |n.q| := by
    change K.sqrt |d^2 * n.q| = _
    rw [abs_mul, abs_of_nonneg (sq_nonneg d), K.sqrt_mul (sq_nonneg _), K.sqrt_sq hd.le]
  simp only [Plane.basis, h3, h2, Hermite.scaled, hq, p.phase_dil hd.ne']
  rw [K.sqrt_mul hd.le, mul_comm d, mul_assoc _ d, ← mul_div_assoc d,
    mul_sub, ← mul_assoc d, hp, mul_assoc, mul_div_assoc, mul_smul]
  rfl

private theorem den_screen (hd : d ≠ 0) (n : Note) (X) :
    penDen d (p.dual n) X = d^2 • p.dual n (dil d X) := by
  have pol (σ a) (i) (hi : dilWeight d i ≠ d) : Plane.pol σ a i = 0 := by
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · exact (hi rfl).elim
    · rfl
  ext i j : 1
  rw [penDen_apply, Matrix.smul_apply]
  suffices (dilWeight d i = d ∧ dilWeight d j = d) ∨ p.dual n (dil d X) i j = 0 by
    rcases this with ⟨e,e'⟩ | e
    · rw [e, e', ← sq, show d^4 = (d^2)^2 by rw [← pow_mul],
        sq (d^2), mul_div_cancel_right₀ _ (pow_ne_zero _ hd)]
    · rw [e, smul_zero, smul_zero]
  refine or_iff_not_imp_left.mpr fun h => ?_
  simp only [Plane.dual, Plane.circ, Matrix.smul_apply, Matrix.of_apply]
  by_cases hi : dilWeight d i = d
  · rw [pol _ _ j (fun e => h ⟨hi,e⟩), mul_zero, zero_div, smul_zero, smul_zero]
  · rw [pol _ _ i hi, zero_mul, zero_div, smul_zero, smul_zero]

theorem dial_dual_of_basis {n n' : Note}
    (hd : d ≠ 0) (hs : n'.spin = n.spin)
    (hb : ∀ X, p.basis n' X = K.sqrt |d| • p.basis n (dil d X)) :
    Dial d (p.dual n) (p.dual n') := by
  refine ⟨hd, funext fun X => ?_⟩
  have e : p.dual n' X = K.sqrt |d| • p.dual n (dil d X) := by
    simp only [Plane.dual, hs, hb, show dil d X 3 = X 3 from one_mul _]
    rw [smul_assoc, smul_comm]
  have hs' := K.sqrt_pos.mpr (abs_pos.mpr hd)
  rw [den_screen hd, Pi.smul_apply, e, smul_smul (lever d), lever,
    div_mul_cancel₀ _ hs'.ne']

theorem dial_dual (hd : 0 < d) (n : Note) :
    Dial d (p.dual n) (p.dual (shrink d n)) :=
  dial_dual_of_basis hd.ne' rfl fun X => by rw [abs_of_pos hd, shrink_pos_basis hd]

theorem shrunk_offset (hd : d ≠ 0) (l : Label) :
    (l.pen d).b ^ 2 / (l.pen d).q = l.b ^ 2 / l.q := by
  change (d*l.b)^2 / (d^2 * l.q) = _
  rw [mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hd)]

theorem shrunk_Λ (hd : d ≠ 0) (n : Note) :
    p.Λ (shrink d n) = p.Λ n := by
  have eq : |d^2*n.q|/(d^2*n.q) = |n.q|/n.q := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg d), mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  simp only [Plane.Λ, Plane.baseKey]
  rw [show |(shrink d n).flat.q| / (shrink d n).flat.q = _ from eq,
    mul_div_assoc p.c, show (shrink d n).flat.B ^ 2 / (shrink d n).flat.q = _ from
      shrunk_offset hd n.lab, ← mul_div_assoc]
  rfl

theorem shrunk_note_Λ (hd : d ≠ 0) (l : Label) (i : Voice) :
    p.Λ ((l.pen d).note i) = p.Λ (l.note i) :=
  shrunk_Λ hd (l.note i)

/-! ## Fitting a window -/

/-- Band and frequency bounds, with angular scale large enough also
for the axial frequency. No gap hypothesis here. -/
structure Span (p : Plane) (w P R : ℝ) (l : Label) : Prop extends FitsWindow w P R l where
  plane : p.Valid w
  top : Price (-R) l.q
  low : Low 0 l.q

namespace Span

variable (h : Span p w P R l)
include h

theorem valid : p.rest.Valid :=
  (h.plane.fieldTape.coat 0).toValid

theorem R_nonneg : 0 ≤ R := h.nonneg.trans h.radial

theorem b_cost : Price (-R) l.b := by
  zprice [h.offset, h.top, h.charge, h.radial]

theorem support {A : Type} [Zero A] {u : K4 → A} (hu : Within P l.q u)
    (X) (hne : u X ≠ 0) : Price (-P) (X 2) :=
  (Roc.price_of_energy h.low (hu X hne)).mono (by karith [h.nonneg])

theorem uniform (hu : Window P R l u) : UniformZ R u :=
  hu.uniform h.radial le_rfl h.b_cost h.top

theorem jet (hu : Window P R l u) {p : ℝ} (hp : Price p u) :
    Price (p-2*R) (jet4 u) :=
  fun _ => price_jet4 h.R_nonneg ((h.uniform hu).hol _) (fun _ _ => hp.apply _)

theorem balance (hd : d ≠ 0) (hq : ExactPrice (-R) (l.pen d).q) :
    Balanced w P R (l.pen d) :=
  ⟨⟨h.geometry, h.nonneg, h.radial, hq.ne_zero, by rw [shrunk_offset hd]; exact h.offset⟩, hq⟩

theorem exists_balance : ∃ d, 0 < d ∧ Cost R d ∧ Balanced w P R (l.pen d) := by
  obtain ⟨x, hx⟩ := exists_exact h.charge
  let e := (R+x)/2
  refine ⟨mon (-e), mon_pos _, ⟨h.R_nonneg,e,?_,?_,ExactPrice.mon _⟩,
    h.balance (mon_pos _).ne' ?_⟩
  · unfold e; karith [hx.price_iff.mp h.top]
  · unfold e; karith [hx.low_iff.mp h.low]
  · change ExactPrice _ (mon (-((R+x)/2)) ^ 2 * l.q)
    zprice [hx]

end Span

/-! ## Plane pass -/

def Gap (p : Plane) (P : ℝ) (l : Label) (g : ℝ) : Prop :=
  ∀ i : Voice, i.Valid l → Price (-P) i.level → Low g (p.Λ (l.note i))

theorem shrunk_valid {i : Voice} :
    i.Valid (l.pen d) ↔ i.Valid l :=
  ⟨fun h => ⟨h.spin,h.int,h.nonneg,h.twist⟩, fun h => ⟨h.spin,h.int,h.nonneg,h.twist⟩⟩

theorem shrunk_member {n} (m : Member P R n) (d) : Member P R (shrink d n) :=
  ⟨⟨m.valid.spin,m.valid.int,m.valid.nonneg⟩, m.level, m.key⟩

variable {gap : ℝ}

theorem shrunk_gap (hd : d ≠ 0) (h : Gap p P l gap) : Gap p P (l.pen d) gap :=
  fun i hi hi' => by rw [shrunk_note_Λ hd]; exact h i (shrunk_valid.mp hi) hi'

theorem shrunk_gapOff (hd : d ≠ 0) {i} (h : GapOff p P l i gap) :
    GapOff p P (l.pen d) i gap :=
  fun j hj ne hj' => by rw [shrunk_note_Λ hd]; exact h j (shrunk_valid.mp hj) ne hj'

namespace Span

variable (h : Span p w P R l)
include h

private theorem of_gapped (kc : Cost R d) (k : Dial d Y Y')
    (gap' : Gapped p P R (l.pen d) Y' gap) :
    Route p.rest P R l Y (gap+7*R) := by
  rw [show gap+7*R = (gap+4*R)+3*R by karith]
  apply k.route kc h.valid
  rw [p.pen_rest k.ne]
  exact ⟨gap'.pass, h.valid⟩

theorem vacant (hg : 0 ≤ gap) (gp : Gap p P l gap) :
    Route p.rest P R l 0 (gap+7*R) :=
  let ⟨_,_,k,b⟩ := h.exists_balance
  h.of_gapped k (.vacant k.ne)
    (((LightTheory.plane h.plane).balance b).vacant hg (shrunk_gap k.ne gp))

theorem retained {i : Voice} (hi : i.Valid l) (m : Member P R (l.note i))
    (hg : 0 ≤ gap) (gp : GapOff p P l i gap) :
    Route p.rest P R l (p.dual (l.note i)) (gap+7*R) :=
  let ⟨_,hd,k,b⟩ := h.exists_balance
  h.of_gapped k (dial_dual hd _)
    (((LightTheory.plane h.plane).balance b).retained (shrunk_valid.mpr hi)
      (shrunk_member m _) hg (shrunk_gapOff k.ne gp))

end Span

/-! ## Plane waves -/

structure Tone (p : Plane) (w P R : ℝ) (n : Note) : Prop extends Span p w P R n.lab where
  mem : Member P R n

theorem self_voice {n : Note} (h : n.Valid) : n.2.Valid n.lab :=
  ⟨h.spin,h.int,h.nonneg,show IntK (n.key-n.key) by rw [sub_self]; exact .zero⟩

theorem sector_weak {h k h' k' : K} {L W L' W' : ℝ} {u}
    (hs : p.Sector l h k L W u) (hl : L ≤ L') (hw : W ≤ W')
    (hh : Price (-L') (h-h')) (hk : Price (-W') (k-k')) :
    p.Sector l h' k' L' W' u := by
  intro i j hi hp hj ne
  obtain ⟨a,b⟩ := hs hi hp hj ne
  rw [← sub_add_sub_cancel i h, ← sub_add_sub_cancel j k]
  exact ⟨(a.mono (neg_le_neg hl)).add hh, (b.mono (neg_le_neg hw)).add hk⟩

namespace Tone

variable {n : Note} (h : Tone p w P R n)
include h

theorem voice : n.2.Valid n.lab := self_voice h.mem.valid

theorem spin : Price 0 n.spin := by
  change Price 0 n.2.spin
  rcases h.voice.spin with e|e
  · exact e.symm ▸ (Price.one (A:=K))
  · exact e.symm ▸ (Price.one (A:=K)).neg

theorem spectral : p.SpectralLaws w := LightTheory.spectral h.plane

theorem analysis : p.WaveAnalysis n :=
  h.spectral.wave h.charge h.mem.valid

theorem sector {u} (hu : Profile n.lab u)
    (hs : p.Sector n.lab n.level n.key 0 w u) :
    Window P R n.lab u :=
  (h.spectral.window_iff h.toFitsWindow hu).mpr
    (sector_weak hs h.nonneg h.geometry (by rw [sub_zero]; exact h.mem.level)
      (by rw [sub_zero]; exact h.mem.key))

theorem basis : Window P R n.lab (p.basis n) :=
  h.sector (h.spectral.basis h.charge h.voice.int h.voice.nonneg).profile
    (h.spectral.basis_sector h.charge h.voice.int h.voice.nonneg h.spin)

theorem wave : Window P R n.lab (p.wave n) :=
  .matrix fun i j => h.sector (h.analysis.wave_profile.entry i j)
    ((h.spectral.wave_sector h.charge h.mem.valid).1 i j)

theorem dual : Window P R n.lab (p.dual n) :=
  .matrix fun i j => h.sector (h.analysis.dual_profile.entry i j)
    ((h.spectral.wave_sector h.charge h.mem.valid).2 i j)

theorem ne : p.dual n ≠ 0 := by
  intro e
  have v := h.analysis.obs
  rw [e, listen_zero_left] at v
  exact zero_ne_one v

theorem plays :
    Plays p.rest P R n.lab (p.dual n) 0 1 (p.wave n)
      ((2 * n.q * p.Λ n : K) : KC) :=
  .mk' h.wave h.analysis.wave_light
    (by rw [add_zero, cast_smul, h.analysis.density]) h.analysis.obs
    (fun e => (h.ne e).elim)

end Tone

/-! ## Wave prices

These particular crude estimates use charge cost at most P.
Then a radial derivative costs at most P, independently of the
angular width, important on a narrow window with P = 0.
-/

private theorem price_pol {σ a : K} (hs : Price 0 σ) (ha : Price 0 a) :
    Price 0 (Plane.pol σ a) := by
  unfold Plane.pol
  zprice [hs,ha]

theorem price_circ {σ a : K} (hs : Price 0 σ) (ha : Price 0 a) :
    Price 0 (Plane.circ σ a) := by
  intro i j
  rw [Plane.circ, Matrix.of_apply]
  zprice [(price_pol hs ha).apply i, (price_pol hs ha).apply j]

private theorem price_sym {e f : Fin 4 → KC} (he : Price 0 e) (hf : Price 0 f) :
    Price 0 (EE.sym e f) := by
  intro i j
  rw [EE.sym, Matrix.of_apply]
  zprice [he.apply i, he.apply j, hf.apply i, hf.apply j]

/-- Mixed component of a circular extension, before multiplying
by the polarization and half. -/
def mixed (p : Plane) (l : Label) (σ : K) (u : K4 → KC) (X : K4) :=
  KC.I * p.circD l σ u X / l.q

theorem read_mixed (p : Plane) (l) (σ) (u) (X) :
    mixed p l σ u X = 2 * p.extend l σ u X 2 3 := by
  let e := ![(0:KC),0,0,1]
  have ee : EE.sym e e 2 3 = 0 := by
    change 0 * 1 + _ = (0:KC)
    simp [e]
  have pe : ∀ a, EE.sym (Plane.pol σ a) e 2 3 = 1 := by
    intro a
    change 1 * 1 + 0 * 0 = (1:KC)
    karith
  have ce : ∀ a, Plane.circ σ a 2 3 = 0 := by
    intro a
    change 1 * 0 / 2 = (0:KC)
    karith
  simp only [mixed, Plane.extend, Matrix.add_apply, Matrix.smul_apply]
  rw [ee, pe, ce]
  simp only [mul_zero, add_zero, zero_add, smul_eq_mul, mul_one]
  rw [mul_div_cancel₀ _ (by norm_num)]

structure ClearTone (p : Plane) (w P R : ℝ) (n : Note) : Prop
    extends Tone p w P R n where
  axial : Price (-P) n.q

theorem sqrt_norm (hp : p.Valid w) (s : K) :
    ExactPrice 0 (K.sqrt (p.A s * p.ρ s)) := by
  zprice [(hp.bounds.A_unit s).exactPrice,(hp.bounds.ρ_unit s).exactPrice,
    mul_pos (hp.A_pos s) (hp.ρ_pos s)]

theorem price_dual_scale (hp : p.Valid w) (s : K) :
    Price 0 (p.A s / (p.Φ * p.ρ s ^ 2)) := by
  zprice [(hp.bounds.A_unit s).exactPrice,(hp.bounds.ρ_unit s).exactPrice,
    hp.bounds.Φ.exactPrice]

namespace ClearTone

variable {n : Note} (h : ClearTone p w P R n)
include h

theorem hermite : Price (-(P/2)) (Hermite.H n.level) :=
  LightTheory.hermite.crude h.voice.int h.voice.nonneg h.nonneg h.mem.level

theorem scaled (x : K) : Price (-P) (Hermite.scaled n.q n.level x) := by
  unfold Hermite.scaled
  zprice [h.hermite.apply (K.sqrt |n.q| * x), h.axial, h.nonneg]

theorem price_basis : Price (-P) (p.basis n) := by
  intro X
  simp only [Plane.basis]
  apply Price.mono (Price.smul (Price.div (h.scaled _) (sqrt_norm h.plane _).low)
    (show Price 0 _ from ?_)) (by karith)
  zprice []

theorem price_dual : Price (-P) (p.dual n) := by
  intro X
  have a : Price 0 (p.A (X 3))⁻¹ := by
    zprice [(h.plane.bounds.A_unit (X 3)).exactPrice]
  exact ((price_dual_scale h.plane _).smul
    ((h.price_basis.apply X).smul (price_circ h.spin a))).mono (by karith)

theorem transverse : Price (-P) n.b := by
  have g : Price (-P) (n.b^2/n.q) := h.offset
  zprice [h.axial, g, show n.q ≠ 0 from h.charge]

variable {φ : K4 → KC} {r : ℝ}

theorem radial_price (hf : Window P R n.lab φ) (pf : Price r φ) (X) :
    Price (r-P) (Cal.D 2 φ X) := by
  have hp : Price (P-2*P) n.lab.q := h.axial.mono (by karith)
  have hh : Hol φ (box ![P,P,P,R] X) :=
    hf.flo.hol_box (hf.hol_disc hp _ _) h.transverse h.axial
  refine hh.price_difZ_box (fun Y _ => pf.apply Y) mem_box_self (fun i => ?_)
  rw [Pi.single_apply]
  split
  · subst i
    exact (Price.one (A:=K)).mono (show P + -P ≤ 0 by karith)
  · exact .zero

theorem circ_price (hf : Window P R n.lab φ) (pf : Price r φ) (X) :
    Price (r-2*P) (p.circD n.lab n.spin φ X) := by
  refine Price.sub ((h.radial_price hf pf X).mono (by karith [h.nonneg])) ?_
  by_cases hz : φ X = 0
  · rw [hz, smul_zero]
    exact .zero
  have pv : Price (-(2*P)) (n.spin * (n.b - p.B (X 3)*X 2*n.q) / p.A (X 3)) := by
    zprice [h.spin, h.transverse,h.axial,h.nonneg,h.support hf.within X hz,
      (h.plane.bounds.B.value (X 3)).price,(h.plane.bounds.A_unit (X 3)).exactPrice]
  exact (pv.smul (pf.apply X)).mono (by karith)

theorem price_wave : Price (-5*P) (p.wave n) := by
  let v := mixed p n.lab n.spin (p.basis n)
  have hv : Window P R n.lab v :=
    ((h.wave.entry 2 3).const_smul (2 : KC)).cong fun X =>
      (read_mixed p n.lab n.spin (p.basis n) X).symm
  have pv : Price (-3*P) v := by
    intro X
    unfold v mixed
    zprice [h.circ_price h.basis h.price_basis X, h.low]
  intro X
  let a := p.A (X 3)
  let z := KC.I *
    (p.circD n.lab n.spin v X + (difZ p.A (X 3) 1 / p.A (X 3)) • p.basis n X) / n.lab.q
  let e := ![0,0,0,(1:KC)]
  have pe : Price 0 e := by unfold e; zprice []
  have pa := (h.plane.bounds.A_unit (X 3)).exactPrice
  have pz : Price (-5*P) (z/4) := by
    unfold z
    zprice [h.circ_price hv pv X, pa, (h.plane.bounds.A.dif (X 3)).price,
      h.price_basis.apply X, h.low, h.nonneg]
  have pv' : Price (-3*P) (v X / 2) := by zprice [pv.apply X]
  change Price _ (p.basis n X • Plane.circ n.spin a
    + (v X / 2) • EE.sym (Plane.pol n.spin a) e + (z / 4) • EE.sym e e)
  refine Price.add (Price.add ?_ ?_) ((pz.smul (price_sym pe pe)).mono (by karith))
  · exact ((h.price_basis.apply X).smul (price_circ h.spin pa.price)).mono (by karith [h.nonneg])
  · exact (pv'.smul (price_sym (price_pol h.spin pa.price) pe)).mono (by karith [h.nonneg])

end ClearTone

/-! ## Meter costs -/

def meter (Y u : MF) (s : K) : KC :=
  nint (fun X => EE.pair (bar Y X) (u X)) s

theorem price_pairings (rf : Reg Y) (ru : Reg u) {r p q : ℝ}
    (hs : ∀ X, Y X ≠ 0 → Price r (X 2)) (pf : Price p Y) (pu : Price q u) :
    Price (p+q+r) (listen Y u) ∧ Price (p+q+r) (meter Y u) := by
  let f X := EE.pair (bar Y X) (u X)
  have hp : Price (p+q) f :=
    fun _ => price_pair ((price_bar_iff.mpr pf).apply _) (pu.apply _)
  have hl := (rf.bar.eePair ru).lifts
  have hs' (X) (hne : f X ≠ 0) : Price r (X 2) := by
    refine hs X fun e => hne ?_
    simp only [f, EE.pair, bar_apply, e, Matrix.zero_apply, map_zero, zero_mul,
      Finset.sum_const_zero]
  rw [listen, couple, price_pi_iff]
  refine ⟨price_pave hl hp hs', fun s => ?_⟩
  rw [meter]
  exact price_nint hl hp hs' s

theorem meter_sub_left (Y v u : MF) :
    meter (Y-v) u = meter Y u - meter v u := by
  funext s
  simp only [meter, nint, bar_sub, Pi.sub_apply, EE.pair, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, integralZ_sub]

theorem meter_sub_right (Y u v : MF) :
    meter Y (u-v) = meter Y u - meter Y v := by
  funext s
  simp only [meter, nint, Pi.sub_apply, EE.pair, Matrix.sub_apply, mul_sub,
    Finset.sum_sub_distrib, integralZ_sub]

/-! ## Iterating a pass

We include some iteration technology common to the two station types.

The perturbed operator produces a source D u (difference of operators
applied to the unknown), which we feed back through the plane inversion.
It's enough that the feedback be contracting for some price gauge,
such as L² energy. Here are the abstract hypotheses. D need not be
linear.
-/

theorem Tile.closed (hq : l.q ≠ 0)
    (h : ∀ a, ∃ v, Tile P R l v ∧ Price a (u-v)) :
    Tile P R l u := by
  refine ⟨Window.of_approx hq
    (fun a => let ⟨_,hv,pv⟩ := h a; ⟨_,hv.w,pv⟩), fun X => ?_⟩
  ext i j : 1
  refine eq_of_price fun a => ?_
  obtain ⟨v,hv,pv⟩ := h a
  have hp : Price a (v X i j - u X i j) :=
    (pv.sub_symm.apply X).entry i j
  rw [← hv.sym.apply X i j] at hp
  exact (show Price a (u X j i-v X j i) from (pv.apply X).entry j i).sub_trans hp

open Filter

theorem grows {e : ℝ} (he : 0 < e) (r p : ℝ) :
    ∀ᶠ n : ℕ in atTop, p ≤ r + n*e :=
  let ⟨m,hm⟩ := exists_nat_gt ((p-r)/e)
  (eventually_ge_atTop m).mono fun _ h =>
    sub_le_iff_le_add'.mp (((div_lt_iff₀ he).mp hm).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) he.le))

theorem complete_steps {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] [PriceComplete A]
    {x : ℕ → A} {r e : ℝ} (he : 0 < e)
    (h : ∀ n : ℕ, Price (r+n*e) (x (n+1)-x n)) :
    ∃ y, ∀ n : ℕ, Price (r+n*e) (y-x n) := by
  have pair (n m : ℕ) (hm : n ≤ m) : Price (r+n*e) (x m - x n) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      exact ((h m).mono (by gcongr)).sub_trans ih
  have hc : PriceCauchy x := by
    intro p
    obtain ⟨n,hn⟩ := (grows he r p).exists
    exact ⟨n, fun i hi j hj => ((pair n i hi).sub_trans (pair n j hj).sub_symm).mono hn⟩
  obtain ⟨y,hy⟩ := hc.complete
  exact ⟨y, fun n => hy.sub_price ((eventually_ge_atTop n).mono (pair n))⟩

/-- Feedback hypotheses: smallness of the difference operator is
measured through inversion. Only on fields in the window. -/
structure Reverb (G : Rest) (P R : ℝ) (l : Label) (Y : MF) (c : ℝ)
    (D : MF → MF) (E : ℝ → MF → Prop) (loss gain : ℝ) : Prop
    extends Route G P R l Y c where
  charge : l.q ≠ 0
  nonneg : 0 ≤ loss
  pos : 0 < gain
  of_price {u : MF} : Tile P R l u → ∀ {r}, Price r u → E r u
  to_price {u : MF} : Tile P R l u → ∀ {r}, E r u → Price (r-loss) u
  zero : D 0 = 0
  feeds {u : MF} : Tile P R l u → Tile P R l (D u)
  improves {u v : MF} : Tile P R l u → Tile P R l v →
    ∀ {r}, E r (u-v) →
    let z := G.answer Y (D u - D v) 0
    E (r+gain) z.1 ∧ Price (r+gain-loss) z.2

/-- Picard iterates, starting at zero. -/
def relax (G : Rest) (Y : MF) (D : MF → MF) (f : MF) (a : KC) : ℕ → MF × KC
  | 0 => 0
  | n+1 => G.answer Y (f + D (relax G Y D f a n).1) a

namespace Reverb

variable {D : MF → MF} {E : ℝ → MF → Prop} {loss gain : ℝ}
variable (h : Reverb G P R l Y c D E loss gain)
include h

section Iteration
variable (hf : Tile P R l f) (ha : Y = 0 → a = 0)
include hf ha

local notation "z" => relax G Y D f a
local notation "T" => fun v => G.answer Y (f+D v) a

theorem next (hu : Tile P R l u) :
    Plays G P R l Y (f+D u) a ((T) u).1 ((T) u).2 :=
  h.toRoute.ans (hf.add (h.feeds hu)) ha

theorem tile (n) : Tile P R l (z n).1 := by
  induction n with
  | zero => rw [relax]; exact .zero
  | succ n ih => rw [relax]; exact (h.next hf ha ih).tile

theorem succ (n) : Plays G P R l Y (f+D (z n).1) a (z (n+1)).1 (z (n+1)).2 := by
  rw [relax.eq_2 G Y D f a n]
  exact h.next hf ha (h.tile hf ha n)

private theorem lip (hu : Tile P R l u) (hv : Tile P R l v)
    {r} (hr : E r (u-v)) :
    E (r+gain) (((T) u).1 - ((T) v).1) ∧ Price (r+gain-loss) ((T) u - (T) v) := by
  have sol := (h.next hf ha hu).sub (h.next hf ha hv) h.valid
  rw [add_sub_add_left_eq_sub, sub_self] at sol
  have k := h.improves hu hv hr
  rw [h.toRoute.identify sol ((h.feeds hu).sub (h.feeds hv))] at k
  exact ⟨k.1, (h.to_price sol.tile k.1).pair k.2⟩

private theorem steps {p} (pf : Price p f) (pa : Price p a) (n : ℕ) :
    E (p-c+n*gain) ((z (n+1)).1 - (z n).1) ∧
    Price (p-c+n*gain-loss) (z (n+1)-z n) := by
  induction n with
  | zero =>
    have k := h.price hf.w hf.sym ha pf pa
    rw [relax.eq_2 G Y D f a 0, relax, Prod.fst_zero, h.zero, add_zero, sub_zero, sub_zero,
      Nat.cast_zero, zero_mul, add_zero]
    exact ⟨h.of_price (h.toRoute.ans hf ha).tile k.fst, k.mono (by karith [h.nonneg])⟩
  | succ n ih =>
    have k := h.lip hf ha (h.tile hf ha (n+1)) (h.tile hf ha n) ih.1
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    -- Fold outputs
    have e (m) : (T) (z m).1 = z (m+1) := (relax.eq_2 ..).symm
    simpa only [e] using k

/- Passing to the limit -/

private theorem converges {p} (pf : Price p f) (pa : Price p a) :
    ∃ u s, Plays G P R l Y (f+D u) a u s ∧
      ∀ n : ℕ, Price (p-c-loss+n*gain) ((u,s)-z n) := by
  obtain ⟨⟨u,s⟩, hp⟩ := complete_steps (x := z) (r := p-c-loss) h.pos
    (fun n => (h.steps hf ha pf pa n).2.mono (by karith))
  have hu : Tile P R l u := by
    refine Tile.closed h.charge fun b => ?_
    obtain ⟨n,hn⟩ := (grows h.pos (p-c-loss) b).exists
    exact ⟨_, h.tile hf ha n, (hp n).fst.mono hn⟩
  have fix : (T) u = (u,s) := by
    refine eq_of_price fun b => ?_
    obtain ⟨n,hn⟩ := (grows h.pos (p-c-loss) (b+loss)).exists
    refine Price.sub_trans ?_ ((hp (n+1)).sub_symm.mono ?_)
    · have hn' := h.tile hf ha n
      rw [relax]
      exact (h.lip hf ha hu hn' (h.of_price (hu.sub hn') (hp n).fst)).2.mono
        (by karith [hn,h.pos])
    · rw [Nat.cast_succ]; karith [hn,h.pos,h.nonneg]
  have k := h.next hf ha hu
  rw [fix] at k
  exact ⟨_, _, k, hp⟩

private theorem fixed (sol : Plays G P R l Y (f+D u) a u s) :
    (T) u = (u,s) :=
  h.toRoute.identify sol (hf.add (h.feeds sol.tile))

theorem unique (hu : Plays G P R l Y (f+D u) a u s)
    (hv : Plays G P R l Y (f+D v) a v t) :
    (u,s) = (v,t) := by
  have improve {b} (hb : E b (u-v)) :
      E (b+gain) (u-v) ∧ Price (b+gain-loss) ((u,s)-(v,t)) := by
    have k := h.lip hf ha hu.tile hv.tile hb
    rw [h.fixed hf ha hu, h.fixed hf ha hv] at k
    exact k
  obtain ⟨p,hp⟩ := (hu.tile.sub hv.tile).w.exists_price
  have hg (n : ℕ) : E (p+n*gain) (u-v) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul,add_zero]
      exact h.of_price (hu.tile.sub hv.tile) hp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (improve ih).1
  refine eq_of_price fun b => ?_
  obtain ⟨n,hn⟩ := (grows h.pos p (b+loss)).exists
  exact (improve (hg n)).2.mono (by karith [hn,h.pos])

theorem estimate (sol : Plays G P R l Y (f+D u) a u s)
    {p} (pf : Price p f) (pa : Price p a) (n : ℕ) :
    Price (p-c-loss+n*gain) ((u,s)-z n) := by
  obtain ⟨_, _, k, hp⟩ := h.converges hf ha pf pa
  rw [h.unique hf ha sol k]
  exact hp n

theorem solve {p} (pf : Price p f) (pa : Price p a) :
    ∃ u s, Plays G P R l Y (f+D u) a u s ∧ Price (p-(c+loss)) (u,s) := by
  obtain ⟨_, _, k, hp⟩ := h.converges hf ha pf pa
  have hk := hp 0
  rw [relax, sub_zero, Nat.cast_zero, zero_mul, add_zero, sub_sub] at hk
  exact ⟨_, _, k, hk⟩

theorem uniform {p} (pf : Price p f) (pa : Price p a) (n) :
    Price (p-(c+loss)) (z n) := by
  obtain ⟨_, _, k, hp⟩ := h.solve hf ha pf pa
  have g : 0 ≤ (n:ℝ) * gain := mul_nonneg (Nat.cast_nonneg _) h.pos.le
  have q := hp.sub ((h.estimate hf ha k pf pa n).mono (by karith [g]))
  rwa [sub_sub_cancel] at q

end Iteration

end Reverb

def diff (G H : Rest) (u : MF) := H.L u - G.L u

variable {H : Rest}

theorem Plays.to_diff (k : Plays H P R l Y f a u s) (G : Rest) :
    Plays G P R l Y (f+diff G H u) a u s :=
  k.move (by rw [diff]; abel)

theorem Plays.of_diff (k : Plays G P R l Y (f+diff G H u) a u s) :
    Plays H P R l Y f a u s :=
  k.move (by rw [diff]; abel)

theorem Reverb.route {E loss gain}
    (h : Reverb G P R l Y c (diff G H) E loss gain) (v : H.Valid) :
    Route H P R l Y (c+loss) := by
  refine Route.of_exists v h.slot h.slot_light ?_
  intro _ _ hf ha _ pf pa
  obtain ⟨_, _, k, hp⟩ := h.solve hf ha pf pa
  exact ⟨_, _, k.of_diff, hp⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
