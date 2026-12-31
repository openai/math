module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Photon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Ladder

/-!
# G archive: cache renderer

We complete the toolkit for representing the residuals
by real formulas. Besides the fields of the seed we now also
need the fields of the cache, including fields indexed by the
lattice of labels.

The other ingredient is a renderer for some data of the catalyst.
Here all we need is a choice with the properties in the codec.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open ZoomCalc Ultra AxK
open scoped FastInstances Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Catalyst (Renderer)

abbrev Reel := Cache ℝ ℂ

/-- All data for the real tests. -/
structure Press where
  D : Renderer
  F : ℝ
  k : ℕ
  u : Seed ℝ
  v : Reel
  a : Catalyst ℝ

def Press.labels (p : Press) := p.D.labels p.a p.u.beats

structure Stock (D : Renderer) (F : ℝ) (k : ℕ)
    (u : Seed ℝ) (v : Reel) (a : Catalyst ℝ) : Prop where
  soft : Boxed F paper u.spacePer v.soft
  phase : ∀ l ∈ D.labels a u.beats,
    Boxed F (Check.phasePrice false 1) u.spacePer (v.phase l)
  geom : ∀ l ∈ D.labels a u.beats,
    Boxed F (Check.wavePrice false 1 k) u.spacePer (v.geom l)
  light : ∀ l ∈ D.labels a u.beats,
    Boxed F (Check.wavePrice false 1 k) u.optPerR (v.light l)
  coat : ∀ l ∈ D.labels a u.beats,
    Boxed F (Check.wavePrice false 1 k) u.spacePer (v.coat l)
  cross : ∀ l ∈ D.labels a u.beats,
    Boxed F (Check.crossPrice false 1 k) u.spacePer (v.cross l)

section
open scoped RealArith

variable [Zoom]

structure Imprint (D : Renderer) (r : ℝ) (k : ℕ)
    (s : Seed K) (u : Hy (Seed ℝ)) (c : Catalyst K) (a : Hy (Catalyst ℝ))
    (w : Cache K KC) (v : Hy Reel) : Prop where
  pos : 0 < r
  height : 0 < k
  print : Printed s u
  works : D.Works c s.beats a u.beats r
  stock : Ev (Stock D (freqR r) k u v a)
  soft : Matches w.soft v.soft
  phase {l : Label K} {l' : Hy (Label ℝ)} : D.Prints c s.beats a u.beats l l' →
    Matches (w.phase l) (v.phase l')
  geom {l : Label K} {l' : Hy (Label ℝ)} : D.Prints c s.beats a u.beats l l' →
    Matches (w.geom l) (v.geom l')
  light {l : Label K} {l' : Hy (Label ℝ)} : D.Prints c s.beats a u.beats l l' →
    Matches (w.light l) (v.light l')
  coat {l : Label K} {l' : Hy (Label ℝ)} : D.Prints c s.beats a u.beats l l' →
    Matches (w.coat l) (v.coat l')
  cross {l : Label K} {l' : Hy (Label ℝ)} : D.Prints c s.beats a u.beats l l' →
    Matches (w.cross l) (v.cross l')

variable {D : Renderer} {s : Seed K} {u : Hy (Seed ℝ)} {r : ℝ} {k : ℕ}
  {c : Catalyst K} {a : Hy (Catalyst ℝ)} {w : Cache K KC} {v : Hy Reel}

local notation "LabelPair" => D.Prints c s.beats a u.beats
local notation "imprint" => Imprint D r k s u c a w v
local notation "run" => (Press.mk D (freqR r) k u v a)

theorem lift_label {l : Label K} (h : D.Works c s.beats a u.beats r)
    (hl : l ∈ (c.labels s.beats).set) :
    ∃ l' : Hy (Label ℝ), LabelPair l l' :=
  let ⟨_,hx⟩ := exists_reads l
  ⟨_,h.snap hl hx⟩

/-! ## Cache storage -/

section
variable {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R] [RepsCart A R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [Reps B S] [RepsCart B S]
    [Deck A] [Deck R] [Sheet R] [Port A R]

variable [TransferTheory] [FilterTheory] {p q : ℝ} {b : A} {d : Hy R}

theorem save_family (hr : 0 < r) (h : D.Works c s.beats a u.beats r)
    (hb : Loop b d) (hq : r*q < p) {f : Label K → A → B}
    (hf : StoredOn (c.labels s.beats).set p (Check.rate true r) b f) :
    ∃ g : Hy (Label ℝ → R → S),
      (∀ {l : Label K} {l' : Hy (Label ℝ)}, LabelPair l l' → Matches (f l) (g l')) ∧
      Ev (∀ l' ∈ D.labels a u.beats, Boxed (freqR r) q d (g l')) := by
  obtain ⟨op,hop⟩ := encoder (B:=B) hr hq hb
  obtain ⟨G,hG⟩ := hf.lift
  let g : Hy (Label ℝ → R → S) := fun l => op (fun y => G (l,y))
  have step {l : Label K} {l' : Hy (Label ℝ)} (hl : LabelPair l l') :
      Matches (f l) (g l') ∧ Ev (Boxed (freqR r) q d (g l')) := by
    have hm : ModelsOn (f l) (fun y => G (l',y)) Set.univ :=
      fun x _ y hx => @hG (l,x) ⟨hl.mem,trivial⟩ (l',y) (hl.reads.pair hx)
    exact hop ⟨hf.price l hl.mem,hf.hol l hl.mem,hf.tile l hl.mem,_,hm⟩ hm
  refine ⟨g,fun hl => (step hl).1,ev_forall.mpr fun l' => ev_imp.mpr fun hv => ?_⟩
  obtain ⟨l,hl⟩ := h.sound hv
  exact (step hl).2

theorem load_family (hr : 0 < r) (h : D.Works c s.beats a u.beats r)
    (hb : Loop b d) (hq : p ≤ r*q) {g : Hy (Label ℝ → R → S)}
    (hg : Ev (∀ l' ∈ D.labels a u.beats, Boxed (freqR r) q d (g l'))) :
    ∃ f : Label K → A → B,
      (∀ {l : Label K} {l' : Hy (Label ℝ)}, LabelPair l l' → Matches (f l) (g l')) ∧
      StoredOn (c.labels s.beats).set p (Check.rate false r) b f := by
  have step (l : Label K) (hl : l ∈ (c.labels s.beats).set) :
      ∃ f : A → B, (∀ {l' : Hy (Label ℝ)}, LabelPair l l' → Matches f (g l')) ∧
        Stored p (Check.rate false r) b f := by
    obtain ⟨l',hz⟩ := lift_label h hl
    obtain ⟨f,hm,hf⟩ := decode (B:=B) hr hq hb (ev_imp.mp (ev_forall.mp hg l') hz.valid)
    refine ⟨f,?_,hf⟩
    intro n hn
    have he (x : Hy R) : Ev (g n x = g l' x) := (h.unique hn hz).mono fun e => by rw [e]
    exact ⟨fun _ _ x hx => (hm.models trivial hx).congr ((he x).mono Eq.symm),
      hm.tame.congr (fun _ _ x _ => he x)⟩
  choose! f hm hf using step
  refine ⟨f,fun hl => hm _ hl.mem hl, fun l hl => (hf l hl).price,
    fun l hl => (hf l hl).hol, fun l hl => (hf l hl).tile, ?_⟩
  exact ⟨fun y => g (D.snap y.1) y.2, fun x hx _ hy =>
    (hm _ hx.1 (h.snap hx.1 hy.fst)).models trivial hy.snd⟩

end

omit [Zoom] in
theorem prices (hr : 0 < r) (hk : 0 < k) :
    r * Check.softPrice false 1 < Check.softPrice true r ∧
    r * Check.phasePrice false 1 < Check.phasePrice true r ∧
    r * Check.wavePrice false 1 k < Check.wavePrice true r k ∧
    r * Check.crossPrice false 1 k < Check.crossPrice true r k ∧
    r * Check.penPrice false 1 k < Check.penPrice true r k ∧
    r * Check.coarse false 1 k < Check.coarse true r k ∧
    r * Check.single false 1 k < Check.single true r k ∧
    r * Check.mean false 1 k < Check.mean true r k ∧
    r * Check.phaseGain false 1 < Check.phaseGain true r := by
  have : 0 < r * k := mul_pos hr (by positivity)
  unfold Check.phaseGain Check.mean Check.single Check.coarse Check.penPrice
    Check.crossPrice Check.wavePrice Check.phasePrice Check.softPrice
  simp only [Bool.cond_true,Bool.cond_false]
  repeat' apply And.intro
  all_goals rarith [this,hr]

variable [TransferTheory] [FilterTheory]

theorem save_reel (hr : 0 < r) (hk : 0 < k) (hp : Printed s u)
    (h : D.Works c s.beats a u.beats r)
    (hb : Check.Bounds true s w c r k) :
    ∃ v : Hy Reel, Imprint D r k s u c a w v := by
  obtain ⟨psoft,pphase,pwave,pcross,_⟩ := prices hr hk
  obtain ⟨soft,msoft,hsoft⟩ := encode hr psoft hp.dial.space_loop hb.soft
  obtain ⟨phase,mphase,hphase⟩ := save_family hr h hp.dial.space_loop pphase hb.phase
  obtain ⟨geom,mgeom,hgeom⟩ := save_family hr h hp.dial.space_loop pwave hb.geom
  obtain ⟨light,mlight,hlight⟩ := save_family hr h hp.dial.opt_loop pwave hb.light
  obtain ⟨coat,mcoat,hcoat⟩ := save_family hr h hp.dial.space_loop pwave hb.coat
  obtain ⟨cross,mcross,hcross⟩ := save_family hr h hp.dial.space_loop pcross hb.cross
  refine ⟨⟨soft,phase,geom,light,coat,cross⟩, hr,hk,hp,h,?_,msoft,
    mphase,mgeom,mlight,mcoat,mcross⟩
  filter_upwards [hsoft,hphase,hgeom,hlight,hcoat,hcross] with _ A B C E F G using ⟨A,B,C,E,F,G⟩

theorem load_reel (hk : 0 < k) (hp : Printed s u)
    (h : D.Works c s.beats a u.beats 1)
    (hv : Ev (Stock D (freqR 1) k u v a)) :
    ∃ w, Imprint D 1 k s u c a w v ∧ Check.Bounds false s w c 1 k := by
  obtain ⟨soft,msoft,hsoft⟩ :=
    decode (B:=Paint K) one_pos (one_mul _).ge hp.dial.space_loop (hv.mono (·.soft))
  obtain ⟨phase,mphase,hphase⟩ :=
    load_family (B:=Bool → K) one_pos h hp.dial.space_loop (one_mul _).ge
      (hv.mono (·.phase))
  obtain ⟨geom,mgeom,hgeom⟩ :=
    load_family (B:=Bool → Sq 4 KC) one_pos h hp.dial.space_loop (one_mul _).ge
      (hv.mono (·.geom))
  obtain ⟨light,mlight,hlight⟩ :=
    load_family (B:=Bool → KC) one_pos h hp.dial.opt_loop (one_mul _).ge
      (hv.mono (·.light))
  obtain ⟨coat,mcoat,hcoat⟩ :=
    load_family (B:=Bool → Paint KC) one_pos h hp.dial.space_loop (one_mul _).ge
      (hv.mono (·.coat))
  obtain ⟨cross,mcross,hcross⟩ :=
    load_family (B:=Paint KC) one_pos h hp.dial.space_loop (one_mul _).ge
      (hv.mono (·.cross))
  exact ⟨⟨soft,phase,geom,light,coat,cross⟩,
    ⟨one_pos,hk,hp,h,hv,msoft,mphase,mgeom,mlight,mcoat,mcross⟩,
    hsoft,hphase,hgeom,hlight,hcoat,hcross⟩

end

/-! ## Real formulas -/

def waveR (a : ℝ) : ℂ :=
  let t := 2 * Real.pi * a
  ⟨Real.cos t, Real.sin t⟩

namespace Press

variable (p : Press)

def hz := p.D.hz p.a p.F

def silk (l : Label ℝ) (x : V 4) : Sq 3 ℝ :=
  let v := sp (Ax.rot (p.u.yaw * x 0 / p.u.lam) (tx 0 (l.slot.pol l.leaf)))
  windowR p.u.toTicks l.slot.chord (p.u.qWallR x) • Matrix.vecMulVec v v

-- Sample phase on the basis to get coefficients of a linear phase.

def wallPhase (l : Label ℝ) (x : V 4) : ℝ :=
  let h := p.D.phase p.a p.F l
  offsetR p.u.toTicks (p.u.qWallR x) * h 1 0 +
    ∑ i, p.u.yWallR x i * h 0 (Pi.single i 1)

def wavelet (l : Label ℝ) (x : V 4) : Potential ℂ :=
  (0, (p.D.weight p.a p.F p.k l * waveR (p.wallPhase l x)) • Tint.wash (p.silk l x))

def base (x : V 4) := Drum.skew (p.v.soft x)

def prepaidR {A B Z : Type} [Add A] [SMul ℝ A] [Tint Z A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (x : A) (d : Label ℝ → Bool → Z) : B :=
  let h v := pairAt f x v v
  f x + ∑ l ∈ p.labels, ∑ i : Bool, (h (Tint.re (d l i)) + h (Tint.im (d l i)))

def dg (l : Label ℝ) (i : Bool) (x : V 4) : Sq 4 ℂ :=
  waveR (p.v.phase l x i) • evenM (p.v.geom l x i)

def da (l : Label ℝ) (i : Bool) (x : TS ℝ) : ℂ :=
  waveR (p.v.phase l (p.u.seatR x) i) * p.v.light l x i

def leg (l : Label ℝ) (i : Bool) (x : V 4) : Paint ℂ :=
  waveR (p.v.phase l x i) • Drum.skew (p.v.coat l x i)

def mixed (l : Label ℝ) (x : V 4) : Paint ℂ :=
  waveR (p.v.phase l x true - p.v.phase l x false) • Drum.skew (p.v.cross l x)

def einLeg (l : Label ℝ) (i : Bool) (x : V 4) : Sq 4 ℂ :=
  var1R (fun g => WAction.B omegaR g x) p.u.g (p.dg l i)

def einMean (x : V 4) : Sq 4 ℝ :=
  p.prepaidR (fun g => WAction.B omegaR g x) p.u.g p.dg

def optLeg (l : Label ℝ) (i : Bool) (x : TS ℝ) : ℂ :=
  var1R (fun v => p.u.klR v.1 v.2 p.u.hiR x) (p.u.g, p.u.aR) (p.dg l i, p.da l i)

def optMean (x : TS ℝ) : ℝ :=
  p.prepaidR (fun v => p.u.klR v.1 v.2 p.u.hiR x) (p.u.g, p.u.aR)
    (fun l i => (p.dg l i, p.da l i))

def fitLeg (l : Label ℝ) (i : Bool) (x : V 4) : Sq 4 ℂ :=
  var1R (fun A => Recipe.fabric p.u.drum A x) p.base (p.leg l i) - p.dg l i x

def fitMean (x : V 4) : Sq 4 ℝ :=
  p.prepaidR (fun A => Recipe.fabric p.u.drum A x) p.base p.leg - p.u.g x

def waveLeg (l : Label ℝ) (i : Bool) (x : V 4) : Paint ℂ :=
  var1R (fun A => Recipe.wave p.u.drum p.u.ink A x) p.base (p.leg l i)

def waveMixed (l : Label ℝ) (x : V 4) : Paint ℂ :=
  let f A := Recipe.wave p.u.drum p.u.ink A x
  var1R f p.base (p.mixed l) + var2R f p.base (p.leg l true) (Tint.bar (p.leg l false))

def waveMean (x : V 4) : Paint ℝ :=
  p.prepaidR (fun A => Recipe.wave p.u.drum p.u.ink A x) p.base p.leg

def traceZ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (A : V 4 → B) (x : V 4) : B × B :=
  (A x, fderiv ℝ A x (-Ax.dr x))

def collapse (l : Label ℝ) (x : V 4) : Paint ℂ × Paint ℂ :=
  traceZ (p.leg l true) x + traceZ (p.leg l false) x -
    (0, tint (fun f => Recipe.initial p.u.drum 0 f x) (p.wavelet l))

def collapseMean (x : V 4) : Paint ℝ × Paint ℝ :=
  let extra := ∑ l ∈ p.labels, Tint.re (traceZ (p.mixed l) x)
  traceZ p.base x + (2 : ℝ) • extra - (0, Recipe.initial p.u.drum p.u.charge p.u.pot x)

def dphase (l : Label ℝ) (i : Bool) (x : V 4) : V 4 :=
  fun j => fderiv ℝ (fun y => p.v.phase l y i) x (Pi.single j 1)

def phaseError (l : Label ℝ) (i : Bool) (x : V 4) : V 4 × ℝ :=
  let k := p.dphase l i x
  (k - p.hz l • p.u.pen.dqR i x, k ⬝ᵥ ((p.u.g x)⁻¹ *ᵥ k))

def gauge (l : Label ℝ) (i : Bool) (x : V 4) : Col 4 ℂ :=
  p.dg l i x *ᵥ Tint.wash (p.u.T x)

end Press

/-! ## Reading the formulas -/

variable [Zoom]
variable {D : Renderer} {s : Seed K} {u : Hy (Seed ℝ)} {r : ℝ} {k : ℕ}
  {c : Catalyst K} {a : Hy (Catalyst ℝ)} {w : Cache K KC} {v : Hy Reel}

local notation "LabelPair" => D.Prints c s.beats a u.beats
local notation "imprint" => Imprint D r k s u c a w v
local notation "run" => (Press.mk D (freqR r) k u v a)

private theorem phase_formula (c : Catalyst K) (r : ℝ) (l : Label K) (t : K) (y : KV 3) :
    c.labelPhase r l t y =
      t * c.labelPhase r l 1 0 + ∑ i, y i * c.labelPhase r l 0 (Pi.single i 1) := by
  let f : K × KV 3 →ₗ[K] K :=
    { toFun := Function.uncurry (c.labelPhase r l)
      map_add' := by
        intro x y
        simp only [Function.uncurry, Catalyst.labelPhase,
          Catalyst.phase,WSlot.tiltPhase,WSlot.launchPhase,WSlot.slotClock,
          leanU,Prod.fst_add,Prod.snd_add,dotProduct_add]
        split_ifs <;> ring
      map_smul' := by
        intro z x
        simp only [Function.uncurry, Catalyst.labelPhase,Catalyst.phase,
          WSlot.tiltPhase,WSlot.launchPhase,WSlot.slotClock, leanU,
          Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_eq_mul,RingHom.id_apply]
        split_ifs <;> ring }
  have he : (t,y) = t • ((1:K),(0:KV 3)) + ∑ i, y i • ((0:K), Pi.single i 1) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  change f (t,y) = _
  rw [he,map_add,map_smul,map_sum]
  simp only [map_smul]
  rfl

namespace Focus

variable {A R : Type} [Sub A] [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
  {x : A} {d : Hy R}

theorem wave {f : A → K} {g : Hy (R → ℝ)} (h : Focus x d f g) :
    Focus x d (fun y => KC.wave (f y)) (fun y => waveR (g y)) :=
  let z := (two.mul (.const .pi_const)).mul h
  ⟨.of_re_im (by simpa [KC.wave,KC.phase,waveR] using z.cos.draw)
    (by simpa [KC.wave,KC.phase,waveR] using z.sin.draw)⟩

theorem halfC :
    Focus x d (fun _ => (2:KC)⁻¹) (fun _ => (2:ℂ)⁻¹) :=
  .const ((Reads.ofNat 2).inv (by norm_num))

theorem formC : Focus x d (fun _ => (Drum.form : Sq 5 KC)) (fun _ => Drum.form) := by
  refine .mat fun i j => ?_
  simp only [Drum.form,Matrix.diagonal_apply]
  split_ifs
  · exact .neg .one
  · exact .one
  · exact .zero

theorem skewC {f : A → Paint KC} {g : Hy (R → Paint ℂ)} (h : Focus x d f g) :
    Focus x d (fun y => Drum.skew (f y)) (fun y => Drum.skew (g y)) :=
  .pi fun i =>
    let a := h.apply i
    halfC.smul (a.sub ((formC.mm a.transpose).mm formC))

end Focus

namespace Imprint

variable (m : Imprint D r k s u c a w v) {t φ : Hy ℝ}
    {l : Label K} {l' : Hy (Label ℝ)}
include m

section

variable {x : KV 4} (h : Plate s u t)
include h

theorem base : Focus x (dt t) w.base (run).base :=
  .pi fun i => ((focus_tile m.soft h.space (m.stock.mono (·.soft.toTiled))).apply i).sk

-- Cannot use notation when declaring variables.

variable (hl : D.Prints c s.beats a u.beats l l')
include hl

theorem phaseFocus : Focus x (dt t) (w.phase l) (v.phase l') :=
  focus_tile (m.phase hl) h.space ((m.stock.and hl.valid).mono fun p =>
    (p.1.phase _ p.2).toTiled)

theorem geomFocus : Focus x (dt t) (w.geom l) (v.geom l') :=
  focus_tile (m.geom hl) h.space ((m.stock.and hl.valid).mono fun p =>
    (p.1.geom _ p.2).toTiled)

theorem coatFocus : Focus x (dt t) (w.coat l) (v.coat l') :=
  focus_tile (m.coat hl) h.space ((m.stock.and hl.valid).mono fun p =>
    (p.1.coat _ p.2).toTiled)

theorem crossFocus : Focus x (dt t) (w.cross l) (v.cross l') :=
  focus_tile (m.cross hl) h.space ((m.stock.and hl.valid).mono fun p =>
    (p.1.cross _ p.2).toTiled)

theorem dg (i : Bool) : Focus x (dt t) (w.dg l i) ((run).dg l' i) :=
  let g := (m.geomFocus (x:=x) h hl).apply i
  ((m.phaseFocus h hl).apply i).wave.smul (Focus.halfC.smul (g.add g.transpose))

theorem leg (i : Bool) : Focus x (dt t) (w.leg l i) ((run).leg l' i) :=
  ((m.phaseFocus h hl).apply i).wave.smul ((m.coatFocus h hl).apply i).skewC

theorem mixed : Focus x (dt t) (w.mixed l) ((run).mixed l') :=
  let p := m.phaseFocus (x:=x) h hl
  ((p.apply true).sub (p.apply false)).wave.smul (m.crossFocus h hl).skewC

theorem gauge (i : Bool) :
    Focus x (dt t) (w.gauge s l i) ((run).gauge l' i) :=
  (m.dg h hl i).mv h.TFocus.wash

theorem phaseError [TransferTheory] (i : Bool) (hg : (s.g x).det ≠ 0) :
    Focus x (dt t) (w.phaseError s c r l i) ((run).phaseError l' i) :=
  let p : Focus x (dt t) (w.dphase l i) ((run).dphase l' i) :=
    .pi fun j => ((m.phaseFocus h hl).apply i).deriv (.basis j)
  .pair (p.sub ((Focus.const (m.works.hz hl)).smul (h.dq i)))
    (p.dot ((h.gFocus.matrix_inv hg).mv p))

omit h m in
theorem chord : Reads l.slot.chord l'.slot.chord :=
  hl.reads.fst.fst.snd.fst

theorem silk : Focus x (dt t) (s.silk l.slot l.leaf) ((run).silk l') := by
  have hp : Reads (l.slot.pol l.leaf) (l'.slot.pol l'.leaf) := by
    have p : Reads l.slot.pol l'.slot.pol :=
      hl.reads.fst.fst.snd.snd.snd.snd
    exact (p.apply l.leaf).congr ((m.works.leaf hl).mono fun e => by rw [e])
  have q := (h.yawAngle (x:=x)).turnVec (.const hp)
  exact ((h.dial.focus_window h.slide (chord hl) _).over
    (g := u.qWallR) h.qWallFocus).smul (q.outer q)

theorem wallPhase (hp : 0 < srad x) :
    Focus x (dt t) (s.wallPhase c r l) ((run).wallPhase l') := by
  have e : s.wallPhase c r l = fun y =>
      s.u (s.qWall y) * c.labelPhase r l 1 0 +
        ∑ i, s.yWall y i * c.labelPhase r l 0 (Pi.single i 1) :=
    funext fun _ => phase_formula ..
  rw [e]
  have o := (h.dial.focus_offset h.slide _).over (g := u.qWallR) (h.qWallFocus (x:=x))
  have basis (i : Fin 3) : Reads (Pi.single i 1 : KV 3) (Pi.single i 1) := by
    intro j
    simp only [Pi.single_apply]
    split
    · exact .one
    · exact .zero
  exact (o.mul (.const (m.works.phase hl .one .zero))).add
    (.total fun i => ((h.yWallFocus hp).apply i).mul (.const (m.works.phase hl .zero (basis i))))

theorem wavelet (hp : 0 < srad x) :
    Focus x (dt t) (s.wavelet c r k l) ((run).wavelet l') :=
  .pair .zero (((Focus.const (m.works.weight k hl)).mul
    (m.wallPhase h hl hp).wave).smul (m.silk h hl).wash)

end

theorem da {x : TS K} (h : Strip s u t φ) (hl : LabelPair l l') (i : Bool) :
    Focus x (dp u.toTicks t φ) (w.da s.toTicks l i) ((run).da l' i) :=
  (((m.phaseFocus h.toPlate hl).over (g := u.seatR) h.seat).apply i).wave.mul
    ((focus_tile (m.light hl) h.opt ((m.stock.and hl.valid).mono fun p =>
      (p.1.light _ p.2).toTiled)).apply i)

variable [TransferTheory]

theorem prepaid
    {A B R S Z T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [AddCommGroup A] [Module K A] [AddCommGroup R] [Module ℝ R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]
    [Hue A Z] [Hue R T] [Tint Z A] [Tint T R]
    {f : A → B} {g : Hy (R → S)} {x : A} {y : Hy R}
    {dg : Label K → Bool → Z} {dg' : Hy (Label ℝ → Bool → T)}
    (hf : Reads (f x) (g y))
    (hs : ∀ {l : Label K} {l' : Hy (Label ℝ)}, LabelPair l l' → ∀ i : Bool,
      Swatch f g x y (dg l i) (dg' l' i) (dg l i) (dg' l' i)) :
    Reads (prepaid (c.labels s.beats) f x dg) ((run).prepaidR g y dg') :=
  hf.add (m.works.sum fun hl => .sum fun i _ =>
    (hs hl i true true).pair.add (hs hl i false false).pair)

end Imprint

omit [Zoom] in
theorem part_fun {A B Z : Type} [Tint Z B] (i : Bool) (f : A → Z) :
    part i f = fun y => part i (f y) := by cases i <;> rfl

theorem Focus.half_fn {A R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [Prices A] [Sub A] [Reps A R]
    {B S W T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [Reps B S] [Reps W T] [Tint W B] [Tint T S] [WashView B S W T]
    {x : A} {d : Hy R} {f : A → W} {g : Hy (R → T)}
    (h : Focus x d f g) (i : Bool) :
    Focus x d (Archive.part i f) (Archive.part i g) := by
  simp only [part_fun]
  exact h.part i

omit [Zoom] in
theorem part_pair {A B Z T : Type} [Tint Z A] [Tint T B] (i : Bool) (x : Z) (y : T) :
    part i (x,y) = (part i x,part i y) := by cases i <;> rfl

variable [TransferTheory]

namespace Imprint

variable (m : Imprint D r k s u c a w v) {t φ : Hy ℝ}
    {l : Label K} {l' : Hy (Label ℝ)}
include m

section

variable {x : TS K} {y : Hy (TS ℝ)} (hy : Shot s u t φ x y) (hc : Clear s x)
include hy hc

theorem opt (hl : LabelPair l l') (i : Bool) :
    Swatch (fun v => s.kl v.1 v.2 s.hi x) (fun v => u.klR v.1 v.2 u.hiR y)
      (s.g,s.a) (u.g,u.aR)
      (w.dg l i,w.da s.toTicks l i) ((run).dg l' i,(run).da l' i)
      (w.dg l i,w.da s.toTicks l i) ((run).dg l' i,(run).da l' i) := by
  intro j n
  simp only [part_pair]
  have g := m.dg (x:=s.seat x) hy.toPlate hl i
  have d := m.da (x:=x) hy.toStrip hl i
  exact hy.slice hc (g.half_fn j) (d.half_fn j) (g.half_fn n) (d.half_fn n)

theorem optLeg (hl : LabelPair l l') (i : Bool) :
    Reads (w.optLeg s l i x) ((run).optLeg l' i y) :=
  (m.opt hy hc hl i).var1

theorem optMean :
    Reads (w.optMean s c x) ((run).optMean y) := by
  unfold Cache.optMean Press.optMean
  exact m.prepaid (hy.opt hc.toRegular) (fun hl i => m.opt hy hc hl i)

end

variable {x : KV 4} {y : Hy (V 4)} (h : Plate s u t) (hy : Spot x t y)
    (hp : 0 < srad x)
include h hy hp

section

variable (hg : (s.g x).det ≠ 0)
include hg

theorem ein (hl : LabelPair l l') (i : Bool) :
    Swatch (fun g => WAction.B omega g x) (fun g => WAction.B omegaR g y)
      s.g u.g (w.dg l i) ((run).dg l' i) (w.dg l i) ((run).dg l' i) :=
  let g := m.dg (x:=x) h hl i
  fun j n => h.slice_ein hy hp hg (g.half_fn j) (g.half_fn n)

theorem einLeg (hl : LabelPair l l') (i : Bool) :
    Reads (w.einLeg s l i x) ((run).einLeg l' i y) :=
  (m.ein h hy hp hg hl i).var1

theorem einMean :
    Reads (w.einMean s c x) ((run).einMean y) := by
  unfold Cache.einMean Press.einMean
  exact m.prepaid (h.ein hy hp hg) (fun hl i => m.ein h hy hp hg hl i)

end

theorem fabric :
    Reads (s.drum.fabric w.base x) (Recipe.fabric u.drum (run).base y) :=
  ((m.base h).talk.fabric h hp).spot hy

theorem fit (hl : LabelPair l l') (i : Bool) :
    Swatch (fun b => s.drum.fabric b x) (fun b => Recipe.fabric u.drum b y)
      w.base (run).base (w.leg l i) ((run).leg l' i) (w.leg l i) ((run).leg l' i) := by
  intro j n
  have g := m.leg (x:=x) h hl i
  have p := (m.base h).push (g.half_fn j) (g.half_fn n)
  exact (Focus.fabric h hp (a := push _ _ _) (b := push _ _ _) p).fixRight hy.reads

theorem fitLeg (hl : LabelPair l l') (i : Bool) :
    Reads (w.fitLeg s l i x) ((run).fitLeg l' i y) :=
  (m.fit h hy hp hl i).var1.sub ((m.dg h hl i).reads hy.reads)

theorem fitMean :
    Reads (w.fitMean s c x) ((run).fitMean y) := by
  unfold Cache.fitMean Press.fitMean
  exact Reads.sub (m.prepaid (m.fabric h hy hp) (fun hl i => m.fit h hy hp hl i))
    (h.gFocus.reads hy.reads)

variable (hr : (s.drum.blank x).det ≠ 0)
include hr

section

variable (hn : (s.drum.fabric w.base x).det ≠ 0)
include hn

theorem wave {f g : KV 4 → Paint KC} {f' g' : Hy (V 4 → Paint ℂ)}
    (hf : Focus x (dt t) f f') (hg : Focus x (dt t) g g') :
    Swatch (fun b => s.drum.wave s.ink b x) (fun b => Recipe.wave u.drum u.ink b y)
      w.base (run).base f f' g g' := by
  intro j n
  have p := (m.base h).push (hf.half_fn j) (hg.half_fn n)
  have z := Focus.ym h hp hr (a := push _ _ _) (b := push _ _ _) p (by rwa [push_zero])
  exact z.fixRight hy.reads

theorem waveLeg (hl : LabelPair l l') (i : Bool) :
    Reads (w.waveLeg s l i x) ((run).waveLeg l' i y) :=
  (m.wave h hy hp hr hn (m.leg h hl i) (m.leg h hl i)).var1

theorem waveMixed (hl : LabelPair l l') :
    Reads (w.waveMixed s l x) ((run).waveMixed l' y) :=
  (m.wave h hy hp hr hn (m.mixed h hl) (m.mixed h hl)).var1.add
    (m.wave h hy hp hr hn (m.leg h hl true) (m.leg h hl false).bar).var2

theorem waveMean :
    Reads (w.waveMean s c x) ((run).waveMean y) := by
  unfold Cache.waveMean Press.waveMean
  exact m.prepaid (((m.base h).talk.ym h hp hr hn).spot hy)
    (fun hl i => m.wave h hy hp hr hn (m.leg h hl i) (m.leg h hl i))

end

omit m h hy hr in
private theorem trace
    {B S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S] [RepsCart B S]
    {f : KV 4 → B} {g : Hy (V 4 → S)}
    (hf : Focus x (dt t) f g) :
    Focus x (dt t) (Cache.traceZ f) (Press.traceZ g) :=
  hf.pair (hf.deriv (drFocus hp).neg)

theorem collapse (hl : LabelPair l l') :
    Reads (w.collapse s c r k l x) ((run).collapse l' y) := by
  have leg i := (trace hp (m.leg h hl i)).reads hy.reads
  have init i := (Focus.initial h hp hr .zero ((m.wavelet h hl hp).half_fn i)).spot hy
  exact ((leg true).add (leg false)).sub (.pair .zero (WashView.pack (init true) (init false)))

theorem collapseMean :
    Reads (w.collapseMean s c x) ((run).collapseMean y) := by
  have init := (Focus.initial h hp hr h.charge h.potFocus).spot hy
  unfold Cache.collapseMean Press.collapseMean
  exact (((trace hp (m.base h)).reads hy.reads).add
    ((Reads.ofNat 2).smul (m.works.sum fun hl =>
      ((trace hp (m.mixed h hl)).part true).reads hy.reads))).sub (.pair .zero init)

end Imprint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
