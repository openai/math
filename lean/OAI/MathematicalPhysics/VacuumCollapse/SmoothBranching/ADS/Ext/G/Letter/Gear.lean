module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff

/-!
# Yang--Mills equation on arbitrary jets

The expanded formula in `Drums`, evaluated on arbitrary two-jets of
connections. We also allow arbitrary background parameter values: useful
for boosting at a wall point then taking a limit. This file proves exact
agreement on actual fields, analyticity/estimates on pads, covariance
and a degeneration formula for the linearization.

Main results:
* `wave_eq`, `fabric_eq`: the finite formula
* `fringe_wave`, `fringe_fabric`: evaluation on fields functorially
  respects `Fringe`, given price-zero determinant
* `fringe_params`: the raw parameters of a good stage have regularity
  `Fringe nearWall 0`
* `Move.Good.wave_par`/`fabric_par`: covariance under internal frame
  change and dilation, as identities on arbitrary jets
* `Degenerate.difZ_wave`: linearization simplifies under conditions
  realized in a boosted wall limit
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.Gear

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open ZoomCalc
open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

/-! ## Parameter space -/

abbrev Gam := Fin 4 → Fin 4 → Fin 4 → K

abbrev Base :=
  (KV 5 × (Fin 4 → KV 5)) × KV 4 × Gam × Sq 5 K

/-- Space of the data kept fixed in varying the connection: primer,
background fields and their first derivatives. -/
abbrev Params := Paint K × Base × (Fin 4 → Base)

def Base.X (u : Base) := u.1.1
def Base.cof (u : Base) := u.1.2
def Base.dw (u : Base) := u.2.1
def Base.gam (u : Base) := u.2.2.1
def Base.tar (u : Base) := u.2.2.2

def Params.primer (p : Params) := p.1
def Params.val (p : Params) := p.2.1
def Params.d (p : Params) := p.2.2

local notation "e" i:arg => (Pi.single i 1 : KV 4)

def dw (x : KV 4) (i : Fin 4) : K :=
  difZ omega x (e i)

def tar (ink : KV 4 → Sq 5 K) (x : KV 4) : Sq 5 K :=
  z x ^ 3 • Drum.sk (ink x)

def base (d : Drum K) (ink : KV 4 → Sq 5 K) (x : KV 4) : Base :=
  ((Drum.X x, d.coframe x 0), dw x, Drum.gamma d.blank x, tar ink x)

def dbase (d : Drum K) (ink : KV 4 → Sq 5 K) (x : KV 4) (a : Fin 4) : Base :=
  ((difZ Drum.X x (e a),
   fun i => difZ (fun y => d.coframe y 0 i) x (e a)),
   fun i => difZ (fun y => dw y i) x (e a),
   fun i j k => difZ (fun y => Drum.gamma d.blank y i j k) x (e a),
   difZ (tar ink) x (e a))

def params (d : Drum K) (ink : KV 4 → Sq 5 K) (x : KV 4) : Params :=
  (d.primer, base d ink x, dbase d ink x)

/-! ## Formula

Matches `Kit.expanded` in `Drums.API`. -/

abbrev J := Bundle (Paint K)

section

variable (p : Params) (j : J)

def coframe (i : Fin 4) : KV 5 :=
  p.val.cof i + j.1 i *ᵥ p.val.X

def dcoframe (a i : Fin 4) : KV 5 :=
  (p.d a).cof i + (j.2.1 a i *ᵥ p.val.X + j.1 i *ᵥ (p.d a).X)

def fabric : Sq 4 K :=
  Matrix.of fun i k =>
    Drum.pair (coframe p j i) (coframe p j k) + p.val.dw i * p.val.dw k

def dfabric (a : Fin 4) : Sq 4 K :=
  Matrix.of fun i k =>
    (Drum.pair (dcoframe p j a i) (coframe p j k) +
     Drum.pair (coframe p j i) (dcoframe p j a k)) +
    ((p.d a).dw i * p.val.dw k + p.val.dw i * (p.d a).dw k)

def gamma : Gam :=
  EE.christ (fabric p j)⁻¹ (dfabric p j)

def shiftGamma : Gam := gamma p j - p.val.gam

def backdrop (b i : Fin 4) : Sq 5 K :=
  j.2.1 b i + Drum.comm (p.primer b) (j.1 i) -
    ∑ c, p.val.gam c b i • j.1 c

def dbackdrop (a b i : Fin 4) : Sq 5 K :=
  j.2.2 a b i + Drum.comm (p.primer b) (j.2.1 a i) -
    ∑ c, ((p.d a).gam c b i • j.1 c + p.val.gam c b i • j.2.1 a c)

def backdrop2 (a b i : Fin 4) : Sq 5 K :=
  dbackdrop p j a b i + Drum.comm (p.primer a) (backdrop p j b i) -
    ∑ c, (p.val.gam c a b • backdrop p j c i + p.val.gam c a i • backdrop p j b c)

def curvature (b i : Fin 4) : Sq 5 K :=
  backdrop p j b i - backdrop p j i b + Drum.comm (j.1 b) (j.1 i)

def emptyR (a i b c : Fin 4) : K :=
  let Γ := p.val.gam
  (p.d a).gam c i b - (p.d i).gam c a b +
    ∑ k, (Γ c a k * Γ k i b - Γ c i k * Γ k a b)

def covTarget (i : Fin 4) : Sq 5 K :=
  (p.d i).tar + Drum.comm (p.primer i + j.1 i) p.val.tar

def wave : Paint K :=
  let A := j.1
  let B := backdrop p j
  let F := curvature p j
  let δ := shiftGamma p j
  fun i =>
    (∑ a, ∑ b, (fabric p j)⁻¹ a b •
      (backdrop2 p j a b i + Drum.comm (A a) (F b i + B b i) +
      ∑ c, (emptyR p a i b c • A c -
            δ c a b • F c i -
            δ c a i • (B b c + B b c + Drum.comm (A b) (A c))))) -
    covTarget p j i

end

/-! ## Exactness -/

section
variable (d : Drum K) (ink : KV 4 → Sq 5 K) (x : KV 4)

theorem coframe_eq (j : J) (i) :
    d.coframe x j.1 i = coframe (params d ink x) j i := by
  change _ = d.coframe x 0 i + j.1 i *ᵥ Drum.X x
  rw [Drum.coframe, Drum.coframe, Pi.zero_apply, add_zero, Matrix.add_mulVec, add_assoc]

theorem fabricAt_eq (j : J) :
    d.fabricAt x j.1 = fabric (params d ink x) j := by
  ext i k
  rw [Drum.fabricAt, Matrix.of_apply, coframe_eq d ink x j, coframe_eq d ink x j]
  rfl

theorem fabric_eq (y : KV 4 → Paint K) :
    d.fabric y x = fabric (params d ink x) (bundle x y) :=
  fabricAt_eq d ink x (bundle x y)

end

section
variable [ArcTheory] [Drums.FrameTheory] {d : Drum K} {x : KV 4} {y : KV 4 → Paint K}
    (hd : d.Framed) (hx : x ∈ Around) (hy : HolAt y x) (ink : KV 4 → Sq 5 K)
include hd hx hy

theorem hasDifZ_coframe (a i) :
    HasDifZ (fun z => coframe (params d ink z) (bundle z y) i) x (e a)
      (dcoframe (params d ink x) (bundle x y) a i) := by
  have c := ((hd.velvet.coframe.hol hx).at_disc mem_disc_self).apply i
  have u := (hd.velvet.X.hol hx).at_disc mem_disc_self
  exact (c.hasDifZ _).add (((hy.hasDifZ _).apply i).bilinear (u.hasDifZ _) (Matrix.mulVecBilin K K))

theorem difZ_fabric (a) :
    difZ (d.fabric y) x (e a) = dfabric (params d ink x) (bundle x y) a := by
  rw [funext (fun z => fabric_eq d ink z y)]
  apply HasDifZ.difZ
  apply hasDifZ_pi_iff.mpr
  intro i
  apply hasDifZ_pi_iff.mpr
  intro j
  have c := hasDifZ_coframe hd hx hy ink a
  have w := (hd.velvet.scale.hol hx).at_disc mem_disc_self
  have s (b) := (w.holAt_difZ_const (e b)).hasDifZ (e a)
  have h := (c i).bilinear ((c j).linear (Matrix.mulVecBilin K K Drum.form)) (dotProductBilin K K)
  exact h.add ((s i).mul (s j))

theorem gamma_eq :
    Drum.gamma (d.fabric y) x = gamma (params d ink x) (bundle x y) := by
  rw [Drum.gamma, fabric_eq d ink, funext (difZ_fabric hd hx hy ink)]
  rfl

theorem difZ_backdrop (a b i) :
    difZ (fun z => d.backdrop y z b i) x (e a) = dbackdrop (params d ink x) (bundle x y) a b i := by
  apply HasDifZ.difZ
  unfold Drum.backdrop dbackdrop
  have dy := hy.hasDifZ (e a)
  have ddy := ((hy.holAt_difZ_const (e b)).hasDifZ (e a)).apply i
  have hc :
      HasDifZ (fun z => Drum.comm (d.primer b) (y z i)) x (e a)
        (Drum.comm (d.primer b) (difZ y x (e a) i)) := by
    have m : HasDifZ (fun _ => d.primer b) x (e a) 0 := .const _
    have h := (m.mul (dy.apply i)).sub ((dy.apply i).mul m)
    rwa [zero_mul, mul_zero, zero_add, add_zero] at h
  refine .sub (ddy.add hc) (.sum (fun c _ => ?_))
  have hg := (hd.velvet.gamma.hol hx).at_disc mem_disc_self
  exact ((((hg.apply c).apply b).apply i).hasDifZ _).smul (dy.apply c)

end

section
variable [ArcTheory] [Drums.FrameTheory]

open Drums

theorem wave_expanded {s : Kit} {x} (hd : s.d.Framed) (hx : x ∈ Around) (hy : HolAt s.A x) :
    s.expanded x = wave (params s.d s.ink x) (bundle x s.A) := by
  let p := params s.d s.ink x
  let j := bundle x s.A
  have hg : s.shiftGamma x = shiftGamma p j :=
    congrArg (· - Drum.gamma s.d.blank x) (gamma_eq hd hx hy s.ink)
  have hu : s.u x = (fabric p j)⁻¹ :=
    congrArg Inv.inv (fabric_eq s.d s.ink x s.A)
  have hb : s.backdrop2 x = backdrop2 p j := by
    funext a b i
    have h : Cal.D a (fun y => s.d.backdrop s.A y b i) x = dbackdrop p j a b i :=
      difZ_backdrop hd hx hy s.ink a b i
    unfold Kit.backdrop2
    dsimp only
    rw [h]; rfl
  unfold Kit.expanded
  rw [hg, hu, hb]
  rfl

theorem wave_eq [Drums.Theory] {d : Drum K} {x} {y : KV 4 → Paint K} {ink}
    (hd : d.Framed) (hx : x ∈ Around) (hf : Kit.FitAt ⟨d, ink, y⟩ x) :
    d.wave ink y x = wave (params d ink x) (bundle x y) :=
  (Drums.Theory.wave_expanded hf).trans (wave_expanded hd hx hf.A)

end

/-! ## Regularity -/

section
variable {Z Z₀ : Type} [Reps Z Z₀] {P : Pad Z}

theorem price_form : Price 0 (Drum.form : Sq 5 K) := by
  intro i j
  rw [Drum.form, Matrix.diagonal_apply]
  split
  · split
    · exact .neg .one
    · exact .one
  · exact .zero

theorem fringe_pair {u v : Z → KV 5} {r s t : ℝ}
    (hu : Fringe P r u) (hv : Fringe P s v) (ht : t ≤ r + s) :
    Fringe P t (fun z => Drum.pair (u z) (v z)) :=
  (hu.dot ((Fringe.const price_form).mulVec hv)).mono (by rw [zero_add]; exact ht)

theorem fringe_comm {u v : Z → Sq 5 K} {r s t : ℝ}
    (hu : Fringe P r u) (hv : Fringe P s v) (ht : t ≤ r + s) :
    Fringe P t (fun z => Drum.comm (u z) (v z)) :=
  ((hu.mul hv).mono ht).sub ((hv.mul hu).mono (by rwa [add_comm]))

theorem fringe_christ {u : Z → Sq 4 K} {v : Z → Fin 4 → Sq 4 K} {r : ℝ}
    (hu : Fringe P 0 u) (hv : Fringe P r v) (i j k) :
    Fringe P r (fun z => EE.christ (u z) (v z) i j k) := by
  have hh : Fringe P 0 (fun _ => (EE.half : K)) :=
    .const (by simpa [EE.half, ← one_add_one_eq_two] using Price.real 2⁻¹)
  unfold EE.christ
  refine (hh.mul (.sum (fun a _ => (hu.entry i a).mul ?_))).mono (by rw [zero_add, zero_add])
  exact (((hv.apply j).entry k a).add ((hv.apply k).entry j a)).sub ((hv.apply a).entry j k)

variable {p : Z → Params} {j : Z → J}

theorem fringe_coframe (hp : Fringe P 0 p) (hj : Fringe P 0 (fun z => (j z).1)) (i) :
    Fringe P 0 (fun z => coframe (p z) (j z) i) := by
  have g := hp.snd.fst.fst
  exact (g.snd.apply i).add (((hj.apply i).mulVec g.fst).mono (by rarith))

theorem fringe_fabric (hp : Fringe P 0 p) (hj : Fringe P 0 (fun z => (j z).1)) :
    Fringe P 0 (fun z => fabric (p z) (j z)) := by
  have w := hp.snd.fst.snd.fst
  have u := fringe_coframe hp hj
  exact .matrix fun i k => .add (fringe_pair (u i) (u k) (by rarith))
    (((w.apply i).mul (w.apply k)).mono (by rarith))

/-- Bounds on jet inputs over a pad, for regularity of the wave
operator. -/
structure Bounds (P : Pad Z) (p : Z → Params) (j : Z → J) : Prop where
  par : Fringe P 0 p
  jet : Fringe P (-1) j
  value : ∀ z ∈ P.s, Price 0 (j z).1
  det : ∀ z ∈ P.s, Low 0 (fabric (p z) (j z)).det

namespace Bounds

variable (h : Bounds P p j)
include h

theorem fst : Fringe P 0 (fun z => (j z).1) :=
  h.jet.fst.reprice h.value

theorem cof (i) : Fringe P 0 (fun z => coframe (p z) (j z) i) :=
  fringe_coframe h.par h.fst i

theorem base : Fringe P 0 (fun z => (p z).val) := h.par.snd.fst
theorem dif (a) : Fringe P 0 (fun z => (p z).d a) := h.par.snd.snd.apply a
theorem pri (i) : Fringe P 0 (fun z => (p z).primer i) := h.par.fst.apply i
theorem val (i) : Fringe P 0 (fun z => (j z).1 i) := h.fst.apply i
theorem dval (a i) : Fringe P (-1) (fun z => (j z).2.1 a i) := (h.jet.snd.fst.apply a).apply i

theorem dcof (a i) : Fringe P (-1) (fun z => dcoframe (p z) (j z) a i) := by
  have d := (h.dif a).fst
  exact .add ((d.snd.apply i).mono (by rarith)) <|
    .add (((h.dval a i).mulVec h.base.fst.fst).mono (by rarith))
      (((h.val i).mulVec d.fst).mono (by rarith))

theorem dg : Fringe P (-1) (fun z => dfabric (p z) (j z)) := by
  refine .pi fun a => .matrix fun i k => ?_
  have w := h.base.snd.fst
  have v := (h.dif a).snd.fst
  exact .add (.add (fringe_pair (h.dcof a i) (h.cof k) (by rarith))
      (fringe_pair (h.cof i) (h.dcof a k) (by rarith))) <|
    (((v.apply i).mul (w.apply k)).add ((w.apply i).mul (v.apply k))).mono (by rarith)

theorem gam (c a b) : Fringe P 0 (fun z => (p z).val.gam c a b) :=
  ((h.base.snd.snd.fst.apply c).apply a).apply b

theorem dgam (a c b i) : Fringe P 0 (fun z => ((p z).d a).gam c b i) :=
  (((h.dif a).snd.snd.fst.apply c).apply b).apply i

theorem back (b i) : Fringe P (-1) (fun z => backdrop (p z) (j z) b i) := by
  unfold backdrop
  exact .sub ((h.dval b i).add (fringe_comm (h.pri b) (h.val i) (by rarith))) <|
    .sum fun c _ => ((h.gam c b i).smul (h.val c)).mono (by rarith)

theorem dback (a b i) : Fringe P (-1) (fun z => dbackdrop (p z) (j z) a b i) := by
  unfold dbackdrop
  have u := ((h.jet.snd.snd.apply a).apply b).apply i
  exact .sub (u.add (fringe_comm (h.pri b) (h.dval a i) (by rarith))) <|
    .sum fun c _ =>
      .add (((h.dgam a c b i).smul (h.val c)).mono (by rarith))
        (((h.gam c b i).smul (h.dval a c)).mono (by rarith))

theorem back2 (a b i) : Fringe P (-1) (fun z => backdrop2 (p z) (j z) a b i) := by
  unfold backdrop2
  exact .sub ((h.dback a b i).add (fringe_comm (h.pri a) (h.back b i) (by rarith))) <|
    .sum fun c _ =>
      .add (((h.gam c a b).smul (h.back c i)).mono (by rarith))
        (((h.gam c a i).smul (h.back b c)).mono (by rarith))

theorem curv (b i) : Fringe P (-1) (fun z => curvature (p z) (j z) b i) :=
  ((h.back b i).sub (h.back i b)).add (fringe_comm (h.val b) (h.val i) (by rarith))

theorem emp (a i b c) : Fringe P 0 (fun z => emptyR (p z) a i b c) := by
  unfold emptyR
  exact .add ((h.dgam a c i b).sub (h.dgam i c a b)) <|
    .sum fun k _ =>
      (((h.gam c a k).mul (h.gam k i b)).sub
        ((h.gam c i k).mul (h.gam k a b))).mono (by rarith)

theorem cov (i) : Fringe P 0 (fun z => covTarget (p z) (j z) i) :=
  (h.dif i).snd.snd.snd.add (fringe_comm ((h.pri i).add (h.val i)) h.base.snd.snd.snd (by rarith))

variable [ArcTheory]

theorem inv : Fringe P 0 (fun z => (fabric (p z) (j z))⁻¹) :=
  (fringe_fabric h.par h.fst).invMatrix h.det

theorem shift (c a b) : Fringe P (-1) (fun z => shiftGamma (p z) (j z) c a b) :=
  (fringe_christ h.inv h.dg c a b).sub ((h.gam c a b).mono (by rarith))

theorem fringe : Fringe P (-2) (fun z => wave (p z) (j z)) := by
  unfold wave
  refine .pi fun i => .sub (.sum fun a _ => .sum fun b _ => ?_) ((h.cov i).mono (by rarith))
  refine ((h.inv.entry a b).smul (q := -2) ?_).mono (by rarith)
  have q := (h.back2 a b i).add
    (fringe_comm (h.val a) ((h.curv b i).add (h.back b i)) (by rarith))
  refine .add (q.mono (by rarith)) (.sum fun c _ => .sub (.sub ?_ ?_) ?_)
  · exact ((h.emp a i b c).smul (h.val c)).mono (by rarith)
  · exact ((h.shift c a b).smul (h.curv c i)).mono (by rarith)
  · have t := ((h.back b c).add (h.back b c)).add
      (fringe_comm (h.val b) (h.val c) (by rarith))
    exact ((h.shift c a i).smul t).mono (by rarith)

end Bounds

theorem fringe_wave [ArcTheory]
    (hp : Fringe P 0 p) (hj : Fringe P (-1) j)
    (hv : ∀ z ∈ P.s, Price 0 (j z).1)
    (hd : ∀ z ∈ P.s, ExactPrice 0 (fabric (p z) (j z)).det) :
    Fringe P (-2) (fun z => wave (p z) (j z)) :=
  Bounds.fringe ⟨hp, hj, hv, fun z h => (hd z h).low⟩

end

/-! ## Regular points -/

def apron (x : J) : Mesh J := .disc 0 (disc 0 x)

theorem cozy_apron {x : J} : (apron x).Cozy :=
  Mesh.cozy_disc fun _ hy => (disc_eq hy).subset

theorem mem_apron {x : J} : x ∈ (apron x).s := mem_disc_self

structure Regular (p : Params) (j : J) : Prop where
  par : Price 0 p
  jet : Price (-1) j
  value : Price 0 j.1
  det : Low 0 (fabric p j).det

namespace Regular

variable [ArcTheory] {q : Params} {x : J}

theorem bounds (h : Regular q x) : Bounds (apron x).pad (fun _ => q) (fun y => y) := by
  have j : Fringe (apron x).pad (-1) (fun y => y) := by
    refine .mesh .id (fun y hy => ?_) (fun _ _ => .id)
    have d : Price 0 (y - x) := High.price hy
    simpa using (d.mono (by rarith)).add h.jet
  have v (y) (hy : y ∈ (apron x).pad.s) : Price 0 y.1 := by
    have d : Price 0 (y - x) := High.price hy
    simpa using d.1.add h.value
  refine ⟨.const h.par, j, v, fun y hy => ?_⟩
  have d := (fringe_fabric (.const h.par) (j.fst.reprice v)).det
  rw [mul_zero] at d
  have u := (d.hol cozy_apron mem_apron).high_sub_disc
    (fun _ hz => d.price hz) hy mem_disc_self (q := 0) hy
  rw [zero_add, sub_zero] at u
  exact fun low => h.det (by simpa using low.sub u)

theorem of_mem (h : Regular q x) {y} (hy : y ∈ disc 0 x) : Regular q y :=
  ⟨h.par, h.bounds.jet.price hy, h.bounds.value y hy, h.bounds.det y hy⟩

theorem hol_wave (h : Regular q x) : HolAt (wave q) x :=
  h.bounds.fringe.holAt cozy_apron mem_apron

theorem hol_fabric (h : Regular q x) : HolAt (fabric q) x :=
  (fringe_fabric h.bounds.par h.bounds.fst).holAt cozy_apron mem_apron

end Regular

/-! ## Stage parameters

In a good stage our raw parameters (computed from actual derivatives)
have price zero on the near-wall region and are analytic.
-/

section
open Drums (FrameTheory)

def ribbon : Mesh (KV 4) :=
  Mesh.disc (σG/1000) Around

theorem ribbon_cozy [FrameTheory] : ribbon.Cozy :=
  Mesh.cozy_disc fun _ hx =>
    (disc_anti (by rarith)).trans (FrameTheory.velvet.disc_subset hx)

theorem of_velvet {A B : Type} [Prices A] [Arcs A] [Reps A B]
    {f : KV 4 → A} (h : Velvet f) : Fringe ribbon.pad 0 f :=
  .mesh h.lift (fun _ => h.price) fun _ hx => (h.hol hx).mono (disc_anti (by rarith))

theorem price_dir (i) : Price 0 (e i) := by
  intro j
  by_cases h : j = i
  · rw [h, Pi.single_eq_same]; exact .one
  · rw [Pi.single_eq_of_ne h]; exact .zero

theorem velvet_dir (i) : Velvet (fun _ => e i) :=
  .const (price_dir i)

theorem velvet_dw [FrameTheory] : Velvet dw :=
  .pi fun i => FrameTheory.velvet.scale.dif (velvet_dir i)

theorem fringe_sk {Z Z₀ : Type} [Reps Z Z₀] {P : Pad Z} {p : ℝ} {f : Z → Sq 5 K}
    (h : Fringe P p f) : Fringe P p (fun z => Drum.sk (f z)) := by
  have c : Fringe P 0 (fun _ => (2 : K)⁻¹) :=
    .const (by simpa [← one_add_one_eq_two] using Price.real 2⁻¹)
  have u : Fringe P 0 (fun _ => (Drum.form : Sq 5 K)) := .const price_form
  exact (c.smul (h.sub (((u.mul h.transpose).mul u).mono (by rarith)))).mono (by rarith)

theorem price_primer {d : Drum K} (h : d.Framed) : Price 0 d.primer := by
  have r : Price 0 (rotGen : Sq 3 K) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact .zero
    · exact .neg .one
    · exact .zero
    · exact .one
    all_goals exact .zero
  have t : Price 0 d.turn := (h.spin.smul r).mono (by rarith)
  have pair {n} {c : K} {x : KV n} (hc : Price 0 c) (hx : Price 0 x) : Price 0 (ktx c x) :=
    Fin.cases hc hx
  have v : Price 0 d.drift := by
    intro i
    cases i using Fin.cases
    · exact pair .zero (pair h.rate.neg .zero)
    · rename_i i
      cases i using Fin.cases
      · exact pair h.rate .zero
      · exact pair .zero (pair .zero (t _))
  have u : Price 0 AxK.dt := by
    intro i
    fin_cases i
    · exact .one
    all_goals exact .zero
  exact fun i => ((u i).smul v).mono (by rarith)

variable {s : Stage}

theorem fringe_ink (h : s.Good) : Fringe ribbon.pad 0 s.seed.ink :=
  .mesh (h.ready.ink.lift.mono (Set.subset_univ _)) (fun x _ => h.ready.ink.price x)
    (fun x _ => h.ready.ink.hol x)

variable [FrameTheory]

theorem velvet_cube : Velvet (fun x => z x ^ 3) := by
  have h := FrameTheory.velvet.depth
  simpa only [pow_succ, pow_zero, one_mul] using (h.mul h).mul h

theorem fringe_tar (h : s.Good) : Fringe ribbon.pad 0 (tar s.seed.ink) :=
  ((of_velvet velvet_cube).smul (fringe_sk (fringe_ink h))).mono (by rarith)

variable [ArcTheory]

theorem fringe_dtar (h : s.Good) (i) :
    Fringe ribbon.pad 0 (fun x => difZ (tar s.seed.ink) x (e i)) := by
  have g := fringe_ink h
  have dg : Fringe ribbon.pad 0 (fun x => difZ s.seed.ink x (e i)) :=
    (g.diff ribbon_cozy (price_dir i)).reprice (fun x _ =>
      h.low.ink (by decide : 1 ≤ 1000) x (v := fun _ => e i) (fun _ => price_dir i))
  have u := of_velvet velvet_cube
  have du := of_velvet (velvet_cube.dif (velvet_dir i))
  refine (((du.smul (fringe_sk g)).add (u.smul (fringe_sk dg))).mono (by rarith)).congr ?_
  intro x hx
  have d₁ := (g.holAt ribbon_cozy hx).hasDifZ (e i)
  have d₂ := (u.holAt ribbon_cozy hx).hasDifZ (e i)
  exact (d₂.smul (d₁.linear Drum.skLinear)).difZ.symm

theorem fringe_params (h : s.Good) (hd : s.seed.drum.Framed) :
    Fringe nearWall 0 (params s.seed.drum s.seed.ink) := by
  have v := hd.velvet
  refine .pair (.const (price_primer hd)) (.pair ?_ (.pi fun a => ?_))
  · exact .pair (.pair (of_velvet v.X) (of_velvet v.coframe))
      (.pair (of_velvet velvet_dw) (.pair (of_velvet v.gamma) (fringe_tar h)))
  · have u := velvet_dir a
    exact .pair (.pair (of_velvet (v.X.dif u))
        (.pi fun i => of_velvet ((v.coframe.apply i).dif u)))
      (.pair (.pi fun i => of_velvet ((velvet_dw.apply i).dif u))
        (.pair (.pi fun i => .pi fun j => .pi fun k =>
          of_velvet ((((v.gamma.apply i).apply j).apply k).dif u))
          (fringe_dtar h a)))

end

/-! ## Covariance

Constant change of frame in the internal space, and dilation in
spacetime. Independent transformations; in a wall zoom one chooses
them together (a singular boost parametrized by the dilation).
-/

/-- The dilation and change of frame. -/
structure Move where
  b : K
  s : KV 5 →ₗ[K] KV 5
  ad : Sq 5 K →ₗ[K] Sq 5 K

namespace Move

structure Good (r : Move) : Prop where
  ne : r.b ≠ 0
  pair (x y) : Drum.pair (r.s x) (r.s y) = Drum.pair x y
  comm (x y) : Drum.comm (r.ad x) (r.ad y) = r.ad (Drum.comm x y)
  eval (x y) : r.ad x *ᵥ r.s y = r.s (x *ᵥ y)

section
variable (r : Move)

def mat (n : ℕ) : Sq 5 K →ₗ[K] Sq 5 K :=
  (r.b ^ n) • r.ad

def paint (n : ℕ) : Paint K →ₗ[K] Paint K where
  toFun u i := r.mat n (u i)
  map_add' u v := funext fun i => map_add _ (u i) (v i)
  map_smul' c u := funext fun i => map_smul _ c (u i)

def jet : J →ₗ[K] J where
  toFun u := (r.paint 1 u.1, fun a => r.paint 2 (u.2.1 a), fun a b => r.paint 3 (u.2.2 a b))
  map_add' _ _ := by simp [Prod.ext_iff, funext_iff]
  map_smul' _ _ := by simp [Prod.ext_iff, funext_iff]

/-- The action on parameters. Note that `X` takes dilation
weight *minus* one; this makes `fabric` invariant. -/
def par (p : Params) : Params :=
  let v := p.val
  (r.paint 1 p.primer,
   ((r.b⁻¹ • r.s v.X, fun i => r.s (v.cof i)), v.dw,
     r.b • v.gam, r.mat 2 v.tar),
   fun a =>
      let w := p.d a
      ((r.s w.X, fun i => r.b • r.s (w.cof i)), r.b • w.dw,
        r.b ^ 2 • w.gam, r.mat 3 w.tar))

theorem mat_apply (n x) : r.mat n x = r.b ^ n • r.ad x := rfl

theorem jet_value (j i) : (r.jet j).1 i = r.mat 1 (j.1 i) := rfl
theorem jet_d (j a i) : (r.jet j).2.1 a i = r.mat 2 (j.2.1 a i) := rfl
theorem jet_dd (j a b i) : (r.jet j).2.2 a b i = r.mat 3 (j.2.2 a b i) := rfl
theorem par_primer (p i) : (r.par p).primer i = r.mat 1 (p.primer i) := rfl
theorem par_gam (p i j k) : (r.par p).val.gam i j k = r.b * (p.val.gam i j k) := rfl
theorem par_dgam (p a i j k) : ((r.par p).d a).gam i j k = r.b ^ 2 * ((p.d a).gam i j k) := rfl

theorem smul_mat (n t x) :
    (r.b * t) • r.mat n x = r.mat (n + 1) (t • x) := by
  rw [mat_apply, mat_apply, pow_succ, map_smul, smul_smul, smul_smul]
  congr 1; ring

theorem smul2_mat (n t x) :
    (r.b ^ 2 * t) • r.mat n x = r.mat (n + 2) (t • x) := by
  rw [mat_apply, mat_apply, pow_add, map_smul, smul_smul, smul_smul]
  congr 1; ring

theorem emptyR_par (p a i b c) : emptyR (r.par p) a i b c = r.b ^ 2 * emptyR p a i b c := by
  simp only [emptyR, par_dgam, par_gam]
  rw [mul_add, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end

namespace Good
variable {r : Move} (h : r.Good)
include h

theorem comm_mat (m n x y) :
    Drum.comm (r.mat m x) (r.mat n y) = r.mat (m + n) (Drum.comm x y) := by
  rw [mat_apply, mat_apply, mat_apply, ← h.comm, Drum.comm, Drum.comm, smul_sub, pow_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]

variable (p : Params) (j : J)

theorem cof (i) :
    coframe (r.par p) (r.jet j) i = r.s (coframe p j i) := by
  change r.s _ + r.mat 1 (j.1 i) *ᵥ (r.b⁻¹ • r.s p.val.X) = _
  rw [mat_apply, pow_one, Matrix.mulVec_smul, Matrix.smul_mulVec, inv_smul_smul₀ h.ne,
    h.eval, ← map_add]; rfl

theorem dcof (a i) :
    dcoframe (r.par p) (r.jet j) a i = r.b • r.s (dcoframe p j a i) := by
  change r.b • r.s _ + (r.mat 2 (j.2.1 a i) *ᵥ (r.b⁻¹ • r.s p.val.X) +
    r.mat 1 (j.1 i) *ᵥ r.s (p.d a).X) = _
  rw [mat_apply, mat_apply, pow_one, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
    sq, mul_smul, inv_smul_smul₀ h.ne, h.eval, h.eval, ← smul_add, ← smul_add, ← map_add, ← map_add]
  rfl

theorem fabric_par : fabric (r.par p) (r.jet j) = fabric p j := by
  ext i k
  simp only [fabric, Matrix.of_apply, h.cof, h.pair]
  rfl

theorem dfabric_par (a i k) :
    dfabric (r.par p) (r.jet j) a i k = r.b * dfabric p j a i k := by
  have L (x y) : Drum.pair (r.b • r.s x) (r.s y) = r.b * Drum.pair x y := by
    rw [← h.pair x y, Drum.pair, smul_dotProduct]; rfl
  have R (x y) : Drum.pair (r.s x) (r.b • r.s y) = r.b * Drum.pair x y := by
    rw [Drum.pair_comm, L, Drum.pair_comm]
  have d (i) : ((r.par p).d a).dw i = r.b * (p.d a).dw i := rfl
  have v : (r.par p).val.dw = p.val.dw := rfl
  simp only [dfabric, Matrix.of_apply, d, v, h.cof, h.dcof, L, R]
  ring

theorem gamma_par (c a b) :
    gamma (r.par p) (r.jet j) c a b = r.b * gamma p j c a b := by
  simp only [gamma, EE.christ, h.dfabric_par, h.fabric_par]
  rw [mul_left_comm r.b]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shift (c a b) :
    shiftGamma (r.par p) (r.jet j) c a b = r.b * shiftGamma p j c a b := by
  simp only [shiftGamma, Pi.sub_apply, h.gamma_par, par_gam, mul_sub]

theorem back (b i) :
    backdrop (r.par p) (r.jet j) b i = r.mat 2 (backdrop p j b i) := by
  simp only [backdrop, jet_d, par_primer, jet_value, par_gam,
    h.comm_mat, smul_mat, map_sub, map_add, map_sum]

theorem dback (a b i) :
    dbackdrop (r.par p) (r.jet j) a b i = r.mat 3 (dbackdrop p j a b i) := by
  simp only [dbackdrop, jet_dd, par_primer, jet_d, jet_value, par_gam, par_dgam,
    h.comm_mat, smul_mat, smul2_mat, map_sub, map_add, map_sum]

theorem back2 (a b i) :
    backdrop2 (r.par p) (r.jet j) a b i = r.mat 3 (backdrop2 p j a b i) := by
  simp only [backdrop2, h.dback, h.back, par_primer, par_gam,
    h.comm_mat, smul_mat, map_sub, map_add, map_sum]

theorem curv (b i) :
    curvature (r.par p) (r.jet j) b i = r.mat 2 (curvature p j b i) := by
  simp only [curvature, h.back, jet_value, h.comm_mat, map_add, map_sub]

theorem target (i) :
    covTarget (r.par p) (r.jet j) i = r.mat 3 (covTarget p j i) := by
  have t : (r.par p).val.tar = r.mat 2 p.val.tar := rfl
  simp only [covTarget, par_primer, jet_value, t, ← map_add, h.comm_mat]
  rw [map_add]
  rfl

theorem wave_par : wave (r.par p) (r.jet j) = r.paint 3 (wave p j) := by
  funext i
  change _ = r.mat 3 (wave p j i)
  simp only [wave, h.back2, h.back, h.curv, h.shift, emptyR_par, h.fabric_par, h.target, jet_value,
    h.comm_mat, smul_mat, smul2_mat, ← map_sub, ← map_add, ← map_sum]
  simp only [← map_smul, ← map_sum, ← map_sub]

end Good
end Move

/-! ## Linearization after the boost limit

Only some pieces of the parameters matter in this calculation.
Keep a constant primer `N`, constant metric `g` (at zero input),
put both sets of Christoffels (and first derivatives of the empty ones)
to zero at this input, and set the value of the gauge target to zero.
Then linearization gives a constant-coefficient operator, even though
some of the background fields could vary.
-/

def top (N : Paint K) (a b i : Fin 4) : J →ₗ[K] Sq 5 K where
  toFun j :=
    j.2.2 a b i + Drum.comm (N b) (j.2.1 a i) +
      Drum.comm (N a) (j.2.1 b i + Drum.comm (N b) (j.1 i))
  map_add' _ _ := by
    have br (m x y) : Drum.comm m (x + y) = Drum.comm m x + Drum.comm m y :=
      by rw [Drum.comm, mul_add, add_mul, add_sub_add_comm]; rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, br]
    abel
  map_smul' t _ := by
    have br (m x) : Drum.comm m (t • x) = t • Drum.comm m x :=
      by rw [Drum.comm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; rfl
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, br, ← smul_add]
    rfl

/-- Constant-coefficient limit operator. -/
def op (N : Paint K) (g : Sq 4 K) : J →ₗ[K] Paint K where
  toFun j i := ∑ a, ∑ b, g⁻¹ a b • top N a b i j
  map_add' _ _ := by funext i; simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' t _ := by funext i; simp [Finset.smul_sum, smul_comm t]

theorem op_pure (N : Paint K) (g : Sq 4 K) (j : J) (h : j.1 = 0) (h' : j.2.1 = 0) :
    op N g j = ∑ a, ∑ b, g⁻¹ a b • j.2.2 a b := by
  funext i
  simp [op, top, h, h', Drum.comm, Finset.sum_apply]

structure Degenerate (p : Params) (N : Paint K) (g : Sq 4 K) : Prop where
  regular : Regular p 0
  primer : p.primer = N
  gam : p.val.gam = 0
  dgam (a) : (p.d a).gam = 0
  metric : fabric p 0 = g
  christ : gamma p 0 = 0
  tar : p.val.tar = 0

namespace Degenerate

-- In the wave formula many factors vanish at the linearization point,
-- so no need to compute derivatives of the inverse metric etc.

private def Tangent (v : J) (f : J → Sq 5 K) (df : Sq 5 K) : Prop :=
  f 0 = 0 ∧ HasDifZ f 0 v df

namespace Tangent

variable {v : J} {f g : J → Sq 5 K} {a b : Sq 5 K}

private theorem add (h : Tangent v f a) (k : Tangent v g b) :
    Tangent v (fun x => f x + g x) (a + b) :=
  ⟨by simp only [h.1, k.1, add_zero], h.2.add k.2⟩

private theorem sub (h : Tangent v f a) (k : Tangent v g b) :
    Tangent v (fun x => f x - g x) (a - b) :=
  ⟨by simp only [h.1, k.1, sub_self], h.2.sub k.2⟩

private theorem comm (h : Tangent v f a) (k : Tangent v g b) :
    Tangent v (fun x => Drum.comm (f x) (g x)) 0 := by
  refine ⟨by simp [h.1, Drum.comm], ?_⟩
  simpa [h.1, k.1] using! (h.2.mul k.2).sub (k.2.mul h.2)

private theorem sum_zero {f : J → Fin 4 → Sq 5 K}
    (h : ∀ i, Tangent v (fun x => f x i) 0) :
    Tangent v (fun x => ∑ i, f x i) 0 := by
  refine ⟨Finset.sum_eq_zero fun i _ => (h i).1, ?_⟩
  simpa using HasDifZ.sum (s := Finset.univ) (fun i _ => (h i).2)

variable [ArcTheory] {w : J → K}

private theorem test (h : Tangent v f a) (hw : HolAt w 0) :
    HasDifZ (fun x => w x • f x) 0 v (w 0 • a) := by
  simpa [h.1] using (hw.hasDifZ v).smul h.2

private theorem null (h : Tangent v f a) (hw : HolAt w 0) (h0 : w 0 = 0) :
    Tangent v (fun x => w x • f x) 0 :=
  ⟨by simp [h.1], by simpa [h0] using h.test hw⟩

end Tangent

variable {p : Params} {N : Paint K} {g : Sq 4 K} (h : Degenerate p N g)
include h

theorem back2 (a b i) (x : J) :
    backdrop2 p x a b i = top N a b i x := by
  simp [backdrop2, dbackdrop, backdrop, top, h.primer, h.gam, h.dgam]

theorem emp (a i b c) : emptyR p a i b c = 0 := by
  simp [emptyR, h.gam, h.dgam]

variable [ArcTheory]

theorem difZ_wave (v : J) : difZ (wave p) 0 v = op N g v := by
  have s := h.regular.bounds
  have A (i) : Tangent v (fun x => x.1 i) (v.1 i) :=
    ⟨rfl, (HasDifZ.id.fst).apply i⟩
  have B (b i) : Tangent v (fun x => backdrop p x b i)
      (difZ (fun x => backdrop p x b i) 0 v) :=
    ⟨by simp [backdrop, Drum.comm], ((s.back b i).holAt cozy_apron mem_apron).hasDifZ v⟩
  have F (b i) : Tangent v (fun x => curvature p x b i)
      (difZ (fun x => curvature p x b i) 0 v) :=
    ⟨by simp [curvature, backdrop, Drum.comm],
      ((s.curv b i).holAt cozy_apron mem_apron).hasDifZ v⟩
  have δ (c a b) := (s.shift c a b).holAt cozy_apron mem_apron
  have δ0 (c a b) : shiftGamma p 0 c a b = 0 := by
    simp [shiftGamma, h.gam, h.christ]
  apply HasDifZ.difZ
  apply hasDifZ_pi_iff.mpr
  intro i
  simp only [wave, h.back2, h.emp, covTarget, h.tar]
  have c0 (x) : Drum.comm x 0 = 0 := by simp [Drum.comm]
  simp only [c0, add_zero]
  rw [← sub_zero (op N g v i)]
  refine HasDifZ.sub ?_ (.const _)
  change HasDifZ _ 0 v (∑ a, ∑ b, g⁻¹ a b • top N a b i v)
  refine .sum (fun a _ => .sum (fun b _ => ?_))
  rw [← h.metric]
  refine Tangent.test ?_ ((s.inv.entry a b).holAt cozy_apron mem_apron)
  have T : Tangent v (top N a b i) (top N a b i v) :=
    ⟨map_zero _, HasDifZ.id.linear _⟩
  have C := (A a).comm ((F b i).add (B b i))
  rw [← add_zero (top N a b i v)]
  refine Tangent.add (by simpa only [add_zero] using T.add C) (.sum_zero (fun c => ?_))
  have e0 := (A c).null (HolAt.const 0) rfl
  have e1 := (F c i).null (δ c a b) (δ0 ..)
  have n := ((B b c).add (B b c)).add ((A b).comm (A c))
  have e2 := n.null (δ c a i) (δ0 ..)
  simpa only [sub_zero] using (e0.sub e1).sub e2

end Degenerate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.Gear
