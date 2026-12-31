module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive.Plate

/-!
# G archive: differential equation renderer

Here we read the spacetime equations, including those involving
the wall fields. This requires having formulas over ℝ for wall
expressions; those just follow the zoom formulas.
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

/-! ## Algebra and curvature -/

variable [Zoom]

namespace Focus
variable {A R : Type} [Sub A] [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
    {x : A} {d : Hy R}

theorem total {ι : Type} [Fintype ι]
    {B S : Type} [AddCommGroup B] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [Reps B S] [RepsGroup B S] {f : A → ι → B} {g : Hy (R → ι → S)}
    (h : ∀ i, Focus x d (fun x => f x i) (fun x => g x i)) :
    Focus x d (fun x => ∑ i, f x i) (fun x => ∑ i, g x i) :=
  .sum fun i _ => h i

theorem half :
    Focus x d (fun _ => (2 : K)⁻¹) (fun _ => (2 : ℝ)⁻¹) :=
  .const ((Reads.ofNat 2).inv (by norm_num))

theorem three : Focus x d (fun _ => (3:K)) (fun _ => 3) := .const (.ofNat 3)

theorem ee_half : Focus x d (fun _ => (EE.half : K)) (fun _ => (EE.half : ℝ)) := by
  simp only [EE.half, map_inv₀,map_ofNat]
  exact half

variable {g u : A → Sq 4 K} {g' u' : Hy (R → Sq 4 ℝ)}
  {w : A → Fin 4 → Sq 4 K} {w' : Hy (R → Fin 4 → Sq 4 ℝ)}

theorem christ (hu : Focus x d u u') (hw : Focus x d w w') (i j k : Fin 4) :
    Focus x d (fun y => EE.christ (u y) (w y) i j k) (fun y => EE.christ (u' y) (w' y) i j k) :=
  let e a b c := (hw.apply a).entry b c
  ee_half.mul (.total fun a => (hu.entry i a).mul (((e j k a).add (e k j a)).sub (e a j k)))

variable {b : A → Fin 4 → Fin 4 → Sq 4 K} {b' : Hy (R → Fin 4 → Fin 4 → Sq 4 ℝ)}

theorem ricci (hu : Focus x d u u') (hw : Focus x d w w') (hb : Focus x d b b') :
    Focus x d (fun y => EE.ricci (u y) (w y) (b y)) (fun y => EE.ricci (u' y) (w' y) (b' y)) :=
  let p := hu.christ hw
  let q l i j k := (hu.christ (hb.apply l) i j k).add
    ((((hu.mm (hw.apply l)).mm hu).neg).christ hw i j k)
  .mat fun j l => .total fun i =>
    ((q i i l j).sub (q l i i j)).add (.total fun a =>
      ((p i i a).mul (p a l j)).sub ((p i l a).mul (p a i j)))

theorem einstein (hg : Focus x d g g') (hu : Focus x d u u') (hw : Focus x d w w')
    (hb : Focus x d b b') :
    Focus x d (fun y => EE.einstein (-3) (g y) (u y) (w y) (b y))
      (fun y => EE.einstein (-3) (g' y) (u' y) (w' y) (b' y)) :=
  let r := hu.ricci hw hb
  r.add ((three.neg.sub (ee_half.mul (.total fun i =>
    .total fun j => (hu.entry i j).mul (r.entry i j)))).smul hg)

end Focus

/-! ## Jets -/

variable {x : KV 4} {y : Hy (V 4)} {t : Hy ℝ}

namespace Focus
open WAction

abbrev Talk {A B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [Reps A B]
    (x : KV 4) (t : Hy ℝ) (f : P → KV 4 → A) (g : Hy (Pr → V 4 → B)) :=
  Focus ((0:P),x) (0,dt t) (fun y => f y.1 y.2) (fun y => g y.1 y.2)

theorem talk {A B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [Reps A B]
    {f : KV 4 → A} {g : Hy (V 4 → B)}
    (h : Focus x (dt t) f g) : Talk x t (fun _ => f) (fun _ => g) :=
  h.sndArg

theorem Talk.spot {A B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [Reps A B]
    {f : P → KV 4 → A} {g : Hy (Pr → V 4 → B)}
    (h : Talk x t f g) (hy : Spot x t y) : Reads (f 0 x) (g 0 y) :=
  (h.fixRight hy.reads).reads0 .zero

variable [TransferTheory]
    {f : P → KV 4 → Sq 4 K} {g : Hy (Pr → V 4 → Sq 4 ℝ)}

theorem dm (h : Talk x t f g) (i : Fin 4) :
    Talk x t (fun p x => EE.Spot.dm (f p) x i) (fun p x => EE.Spot.dm (g p) x i) :=
  Focus.mat fun j k => (h.entry j k).right (.basis i)

theorem jet (h : Talk x t f g) :
    Talk x t (fun p => jet (f p)) (fun p => jet (g p)) :=
  h.pair (.pair (.pi fun i => h.dm i) (.pi fun i => .pi fun j => (h.dm j).dm i))

theorem wjet (h : Talk x t f g) (hp : 0 < srad x) :
    Talk x t (fun p => wjet omega (f p)) (fun p => wjet omegaR (g p)) :=
  let z := (omegaFocus (t := t) hp).talk
  let d i := z.right (.basis i)
  let dg i := h.dm i
  h.pair (.pair (.pi fun i =>
    (z.smul (dg i)).sub ((two.mul (d i)).smul h)) (.pi fun i => .pi fun j =>
      (((z.pow 2).smul ((dg j).dm i)).sub
        ((two.mul z).smul
          (((((d j).right (.basis i)).smul h).add ((d j).smul (dg i))).add ((d i).smul (dg j))))).add
          ((((Focus.const (.ofNat 6)).mul (d i)).mul (d j)).smul h)))

theorem B (h : Talk x t f g) (hp : 0 < srad x) (hn : (f 0 x).det ≠ 0) :
    Talk x t (fun p => B omega (f p)) (fun p => B omegaR (g p)) :=
  let j := h.wjet hp
  j.fst.einstein (h.matrix_inv hn) j.snd.fst j.snd.snd

end Focus

variable {s : Seed K} {u : Hy (Seed ℝ)}

theorem Plate.ein [TransferTheory] (h : Plate s u t) (hy : Spot x t y)
    (hp : 0 < srad x) (hn : (s.g x).det ≠ 0) :
    Reads (s.ein x) (u.einR y) :=
  (h.gFocus.talk.B hp hn).spot hy

theorem Plate.slice_ein [TransferTheory] (h : Plate s u t) (hy : Spot x t y)
    (hp : 0 < srad x) (hn : (s.g x).det ≠ 0)
    {v w : KV 4 → Sq 4 K} {v' w' : Hy (V 4 → Sq 4 ℝ)}
    (hv : Focus x (dt t) v v') (hw : Focus x (dt t) w w') :
    Slice (fun g => WAction.B omega g x) (fun g => WAction.B omegaR g y)
      s.g u.g v v' w w' :=
  let f : Focus.Talk x t (push s.g v w) (push u.g v' w') := h.gFocus.push hv hw
  (f.B hp (by rwa [push_zero])).fixRight hy.reads

/-! ## Wall recipes over ℝ -/

namespace Recipe

def sdir (x : V 4) : V 3 := dir (sp x)

def dangle (d : Drum ℝ) (x : V 4) := d.dangleAlg (Ax.srad x) (sdir x)

section

def roundQ (x : V 4) : Sq 3 ℝ :=
  1 - Matrix.vecMulVec (sdir x) (sdir x)

def tick (d : Drum ℝ) (x : V 4) : V 4 :=
  d.rate⁻¹ • (Ax.dt - d.spin • Ax.axis x)

def tangent (x : V 4) (i : Fin 3) : V 4 :=
  tx 0 (Ax.srad x • (roundQ x i))

def grad (f : V 4 → ℝ) (x : V 4) : V 3 :=
  fun i => fderiv ℝ f x (tangent x i)

def divV (f : V 4 → V 3) (x : V 4) : ℝ :=
  ∑ i, fderiv ℝ f x (tangent x i) i

def divM (f : V 4 → Sq 3 ℝ) (x : V 4) : V 3 :=
  roundQ x *ᵥ ∑ i, fderiv ℝ f x (tangent x i) i

def tf (x : V 4) (m : Sq 3 ℝ) : Sq 3 ℝ :=
  let h := evenM (roundQ x * m * roundQ x)
  h - (h.trace/2) • roundQ x

def stretch (f : V 4 → V 3) (x : V 4) : Sq 3 ℝ :=
  tf x (Matrix.of fun i => fderiv ℝ f x (tangent x i))

def starGrad (f : V 4 → ℝ) (x : V 4) : V 3 :=
  crossProduct (sdir x) (grad f x)

def lap (f : V 4 → ℝ) : V 4 → ℝ :=
  - divV (grad f)

def lapTwo (f : V 4 → ℝ) : V 4 → ℝ :=
  lap f - (2 : ℝ) • f

variable (d : Drum ℝ)

def dot (f : V 4 → ℝ) (x : V 4) : ℝ :=
  fderiv ℝ f x (tick d x)

def dotM (f : V 4 → Sq 3 ℝ) (x : V 4) : Sq 3 ℝ :=
  fderiv ℝ f x (tick d x) + d.rate⁻¹ • (d.turn * f x - f x * d.turn)

def dress (x : V 4) (t : Facet ℝ) : Sq 4 ℝ :=
  let L := dangle d x
  let v := Lᵀ *ᵥ t.2.1
  t.1 • Matrix.vecMulVec d.dtime d.dtime +
    Matrix.vecMulVec d.dtime v + Matrix.vecMulVec v d.dtime +
    Lᵀ * (t.2.2 + (t.1/2) • roundQ x) * L

def central (c : Charges ℝ) (x : V 4) : Facet ℝ :=
  let j := sp (Ax.rot (-(d.spin * x 0)) (tx 0 c.2))
  (c.1, crossProduct (sdir x) j, 0)

def soft (A B : V 4 → ℝ) (x : V 4) : Facet ℝ :=
  let u := -lapTwo (dot d A)
  let v := lapTwo B
  let p := (2 : ℝ) • dot d (dot d A) + lap A
  let q := (-2 : ℝ) • dot d B
  (lap (lapTwo A) x, grad u x + starGrad v x, stretch (grad p + starGrad q) x)

def hard (raw : V 4 → Sq 3 ℝ) (x : V 4) : Facet ℝ :=
  let P := fun y => tf y (raw y)
  let j := divV (divM P)
  let Y := dotM d (dotM d P) - stretch (divM P) + P
  (dot d j x, divM Y x + (2 : ℝ)⁻¹ • grad j x, dotM d Y x)

def make (c : Charges ℝ) (f : V 4 → Potential ℝ) : V 4 → Facet ℝ :=
  central d c + soft d (fun x => (f x).1.1) (fun x => (f x).1.2) +
    hard d (fun x => (f x).2)

def stress (c : Charges ℝ) (f : V 4 → Potential ℝ) (x : V 4) : Sq 4 ℝ :=
  dress d x (make d c f x)

end

def pair (u v : V 5) : ℝ := u ⬝ᵥ (Drum.form *ᵥ v)

def wedge (u v : V 5) : Sq 5 ℝ :=
  (Matrix.vecMulVec u v - Matrix.vecMulVec v u) * Drum.form

def X (x : V 4) : V 5 :=
  tx 1 (tx 0 (Real.sin (Ax.srad x) • sdir x))

variable (d : Drum ℝ)

def drift : Sq 5 ℝ :=
  let rows := fun i => tx 0 (tx 0 (d.turn i))
  Matrix.of <| Fin.cons (tx 0 (tx (-d.rate) 0))
              (Fin.cons (tx d.rate 0) rows)

def primer : Paint ℝ :=
  fun i => Ax.dt i • drift d

def coframe (x : V 4) (a : Paint ℝ) (i : Fin 4) : V 5 :=
  fderiv ℝ X x (Pi.single i 1) + (primer d i + a i) *ᵥ X x

def fabricAt (x : V 4) (a : Paint ℝ) : Sq 4 ℝ :=
  Matrix.of fun i j =>
    pair (coframe d x a i) (coframe d x a j) +
      fderiv ℝ omegaR x (Pi.single i 1) * fderiv ℝ omegaR x (Pi.single j 1)

def fabric (A : V 4 → Paint ℝ) (x : V 4) : Sq 4 ℝ :=
  fabricAt d x (A x)

def slope (x : V 4) (tau : Sq 4 ℝ) : Paint ℝ :=
  fun i =>
    let h := (d.blankR x)⁻¹ * tau
    (3/2 : ℝ) • wedge (X x) (∑ j, h j i • coframe d x 0 j)

def initial (c : Charges ℝ) (f : V 4 → Potential ℝ) (x : V 4) : Paint ℝ :=
  slope d x (stress d c f x)

def gamma (g : V 4 → Sq 4 ℝ) (x : V 4) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  EE.christ (g x)⁻¹ (fun i => fderiv ℝ g x (Pi.single i 1))

def comm (p q : Sq 5 ℝ) : Sq 5 ℝ :=
  p * q - q * p

def backdrop (A : V 4 → Paint ℝ) (x : V 4) (i j : Fin 4) : Sq 5 ℝ :=
  fderiv ℝ A x (Pi.single i 1) j + comm (primer d i) (A x j) -
    ∑ p, gamma d.blankR x p i j • A x p

def curvature (A : V 4 → Paint ℝ) (x : V 4) (i j : Fin 4) : Sq 5 ℝ :=
  backdrop d A x i j - backdrop d A x j i + comm (A x i) (A x j)

def DivF (A : V 4 → Paint ℝ) (x : V 4) : Sq 5 ℝ :=
  ∑ i, ∑ j, (fabric d A x)⁻¹ i j • backdrop d A x i j

def gauge (ink : V 4 → Sq 5 ℝ) (A : V 4 → Paint ℝ) (x : V 4) : Sq 5 ℝ :=
  DivF d A x - zR x ^ 3 • Drum.sk (ink x)

def cov (A : V 4 → Paint ℝ) (f : V 4 → Sq 5 ℝ) (x : V 4) : Paint ℝ :=
  fun i => fderiv ℝ f x (Pi.single i 1) + comm (primer d i + A x i) (f x)

def yang (A : V 4 → Paint ℝ) (x : V 4) : Paint ℝ :=
  let F := curvature d A
  let g := fabric d A
  fun c => ∑ i, ∑ j, (g x)⁻¹ i j •
    (cov d A (fun y => F y j c) x i -
      (∑ p, gamma g x p i j • F x p c) -
      (∑ p, gamma g x p i c • F x j p))

def wave (ink : V 4 → Sq 5 ℝ) (A : V 4 → Paint ℝ) (x : V 4) : Paint ℝ :=
  yang d A x + cov d A (gauge d ink A) x

end Recipe

/-! ## Reference expressions -/

theorem baseTime : Focus x (dt t) (fun _ => AxK.dt) (fun _ => Ax.dt) :=
  .vec4 .one .zero .zero .zero

theorem roundQ (hp : 0 < srad x) :
    Focus x (dt t) Wall.roundQ Recipe.roundQ :=
  .sub .one ((dirFocus hp).outer (dirFocus hp))

namespace Plate
variable (h : Plate s u t)
include h

theorem turn :
    Focus x (dt t) (fun _ => s.drum.turn) (fun _ => u.drum.turn) :=
  .smul (.const h.dial.spin)
    (.ofMatrix (.vec3 (.vec3 .zero (.neg .one) .zero) (.vec3 .one .zero .zero) .zero))

theorem rate :
    Focus x (dt t) (fun _ => s.rate) (fun _ => u.rate) :=
  .const h.dial.rate

theorem rate_inv :
    Focus x (dt t) (fun _ => s.rate⁻¹) (fun _ => u.rate⁻¹) :=
  h.rate.inv ((by norm_num : (0:K)<0.999).trans_le h.good.rate_mem.1).ne'

theorem dangle (hp : 0 < srad x) :
    Focus x (dt t) s.drum.dangle (Recipe.dangle u.drum) :=
  .ofMatrix (.pi fun i =>
    .finCons ((h.turn.mv (dirFocus hp)).apply i)
      (.pi fun j => ((roundQ hp).entry i j).div (radiusFocus hp) hp.ne'))

theorem dtime :
    Focus x (dt t) (fun _ => s.drum.dtime) (fun _ => u.drum.dtime) :=
  .vec4 h.rate .zero .zero .zero

theorem blank (hp : 0 < srad x) :
    Focus x (dt t) s.drum.blank u.drum.blankR := by
  have e (y : V 4) : sp (Ax.dr y) = Recipe.sdir y := by
    ext i
    simp only [sp,Ax.dr,tx,Fin.cons_succ]
    rfl
  unfold Drum.blankR
  simp only [e]
  have L := h.dangle hp
  exact (((drFocus hp).outer (drFocus hp)).sub (h.dtime.outer h.dtime)).add
    (((radiusFocus hp).sin.pow 2).smul (L.transpose.mm L))

theorem rim [TransferTheory] (hy : Spot x t y) (hp : 0 < srad x) :
    Reads (s.rim x) (u.rimR y) :=
  (h.gFocus.talk.jet.spot hy).sub ((h.blank hp).talk.jet.spot hy)

theorem primer :
    Focus x (dt t) (fun _ => s.drum.primer) (fun _ => Recipe.primer u.drum) :=
  .pi fun i => (baseTime.apply i).smul (.ofMatrix
    (.finCons (.finCons .zero (.finCons h.rate.neg .zero))
      (.finCons (.finCons h.rate .zero)
        (.pi fun j => .finCons .zero (.finCons .zero (h.turn.row j))))))

theorem tick : Focus x (dt t) (Wall.tick s.drum) (Recipe.tick u.drum) :=
  h.rate_inv.smul (baseTime.sub (.smul (.const h.dial.spin) axisFocus))

end Plate

/-! ## Wall potential -/

theorem tangent (hp : 0 < srad x) (i : Fin 3) :
    Focus x (dt t) (fun y => Wall.tangent y i) (fun y => Recipe.tangent y i) :=
  .finCons .zero ((radiusFocus hp).smul ((roundQ hp).row i))

namespace Focus

variable {a : KV 4 → K} {a' : Hy (V 4 → ℝ)}
    {f g : KV 4 → KV 3} {f' g' : Hy (V 4 → V 3)}
    {b : KV 4 → Sq 3 K} {b' : Hy (V 4 → Sq 3 ℝ)}

theorem cross (hf : Focus x (dt t) f f') (hg : Focus x (dt t) g g') :
    Focus x (dt t) (fun y => crossProduct (f y) (g y)) (fun y => crossProduct (f' y) (g' y)) := by
  have e i j := ((hf.apply i).mul (hg.apply j)).sub ((hf.apply j).mul (hg.apply i))
  refine .pi fun i => ?_
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

variable (hp : 0 < srad x)
include hp

theorem tf (hb : Focus x (dt t) b b') :
    Focus x (dt t) (fun y => Wall.tf y (b y)) (fun y => Recipe.tf y (b' y)) :=
  let m := ((roundQ hp).mm hb).mm (roundQ hp)
  let r := half.smul (m.add m.transpose)
  r.sub ((r.trace.div two (by norm_num)).smul (roundQ hp))

variable [TransferTheory]

theorem gradWall (ha : Focus x (dt t) a a') :
    Focus x (dt t) (Wall.grad a) (Recipe.grad a') :=
  .pi fun i => ha.deriv (tangent hp i)

theorem divV (hf : Focus x (dt t) f f') :
    Focus x (dt t) (Wall.divV f) (Recipe.divV f') :=
  .total fun i => (hf.deriv (tangent hp i)).apply i

theorem divM (hb : Focus x (dt t) b b') :
    Focus x (dt t) (Wall.divM b) (Recipe.divM b') :=
  (roundQ hp).mv (.total fun i => (hb.deriv (tangent hp i)).row i)

theorem stretch (hf : Focus x (dt t) f f') :
    Focus x (dt t) (Wall.stretch f) (Recipe.stretch f') :=
  tf hp (.ofMatrix (.pi fun i => hf.deriv (tangent hp i)))

theorem starGrad (ha : Focus x (dt t) a a') :
    Focus x (dt t) (Wall.starGrad a) (Recipe.starGrad a') :=
  (dirFocus hp).cross (ha.gradWall hp)

theorem lap (ha : Focus x (dt t) a a') :
    Focus x (dt t) (Wall.lap a) (Recipe.lap a') :=
  ((ha.gradWall hp).divV hp).neg

theorem lapTwo (ha : Focus x (dt t) a a') :
    Focus x (dt t) (Wall.lapTwo a) (Recipe.lapTwo a') :=
  (ha.lap hp).sub (two.mul ha)

omit hp
variable (h : Plate s u t)
include h

theorem dotTime (ha : Focus x (dt t) a a') :
    Focus x (dt t) (Wall.dot s.drum a) (Recipe.dot u.drum a') :=
  ha.deriv h.tick

theorem dotM (hb : Focus x (dt t) b b') :
    Focus x (dt t) (Wall.dotM s.drum b) (Recipe.dotM u.drum b') :=
  (hb.deriv h.tick).add (h.rate_inv.smul ((h.turn.mm hb).sub (hb.mm h.turn)))

include hp

theorem hard (hb : Focus x (dt t) b b') :
    Focus x (dt t) (Wall.hard s.drum b) (Recipe.hard u.drum b') :=
  let v := hb.tf hp
  let d := v.divM hp
  let j := d.divV hp
  let w := (((v.dotM h).dotM h).sub (d.stretch hp)).add v
  .pair (j.dotTime h) (.pair ((w.divM hp).add (half.smul (j.gradWall hp))) (w.dotM h))

theorem soft {c : KV 4 → K} {c' : Hy (V 4 → ℝ)}
    (ha : Focus x (dt t) a a') (hc : Focus x (dt t) c c') :
    Focus x (dt t) (Wall.soft s.drum a c) (Recipe.soft u.drum a' c') :=
  let d := ha.dotTime h
  let r := (d.lapTwo hp).neg
  let p := (two.mul (d.dotTime h)).add (ha.lap hp)
  let q := two.neg.mul (hc.dotTime h)
  .pair ((ha.lapTwo hp).lap hp) (.pair ((r.gradWall hp).add ((hc.lapTwo hp).starGrad hp))
    (((p.gradWall hp).add (q.starGrad hp)).stretch hp))

variable {c : Charges K} {c' : Hy (Charges ℝ)}
  {p : KV 4 → Potential K} {p' : Hy (V 4 → Potential ℝ)}

omit [TransferTheory] in
theorem central (hc : Reads c c') :
    Focus x (dt t) (Wall.central s.drum c) (Recipe.central u.drum c') :=
  .pair (.const hc.fst) (.pair
    ((dirFocus hp).cross (h.spinAngle.neg.turnVec (.const hc.snd))) .zero)

theorem stress (hc : Reads c c') (hf : Focus x (dt t) p p') :
    Focus x (dt t) (Wall.stress s.drum c p) (Recipe.stress u.drum c' p') :=
  let r := ((central hp h hc).add (soft hp h hf.fst.fst hf.fst.snd)).add (hard hp h hf.snd)
  let L := h.dangle hp
  let v := L.transpose.mv r.snd.fst
  let b := r.snd.snd.add ((r.fst.div two (by norm_num)).smul (roundQ hp))
  (((r.fst.smul (h.dtime.outer h.dtime)).add (h.dtime.outer v)).add (v.outer h.dtime)).add
    ((L.transpose.mm b).mm L)

end Focus

/-! ## Drum system -/

namespace Focus

section

variable {A R : Type} [Sub A] [Prices A] [NormedAddCommGroup R] [NormedSpace ℝ R] [Reps A R]
    {x : A} {d : Hy R}

theorem form : Focus x d (fun _ => (Drum.form : Sq 5 K)) (fun _ => Drum.form) := by
  refine .mat fun i j => ?_
  simp only [Drum.form,Matrix.diagonal_apply]
  split_ifs
  · exact .neg .one
  · exact .one
  · exact .zero

theorem wedge {f g : A → KV 5} {f' g' : Hy (R → V 5)}
    (hf : Focus x d f f') (hg : Focus x d g g') :
    Focus x d (fun y => Drum.wedge (f y) (g y)) (fun y => Recipe.wedge (f' y) (g' y)) :=
  ((hf.outer hg).sub (hg.outer hf)).mm form

variable {f g : A → Sq 5 K} {f' g' : Hy (R → Sq 5 ℝ)}

theorem sk (hf : Focus x d f f') :
    Focus x d (fun y => Drum.sk (f y)) (fun y => Drum.sk (f' y)) :=
  half.smul (hf.sub ((form.mm hf.transpose).mm form))

theorem comm (hf : Focus x d f f') (hg : Focus x d g g') :
    Focus x d (fun y => Drum.comm (f y) (g y)) (fun y => Recipe.comm (f' y) (g' y)) :=
  (hf.mm hg).sub (hg.mm hf)

end

theorem X (hp : 0 < srad x) : Focus x (dt t) Drum.X Recipe.X :=
  .finCons .one (.finCons .zero ((radiusFocus hp).sin.smul (dirFocus hp)))

variable [TransferTheory]

theorem gamma {f : P → KV 4 → Sq 4 K} {g : Hy (Pr → V 4 → Sq 4 ℝ)}
    (hf : Talk x t f g) (hn : (f 0 x).det ≠ 0) (i j k : Fin 4) :
    Talk x t (fun p x => Drum.gamma (f p) x i j k) (fun p x => Recipe.gamma (g p) x i j k) :=
  (hf.matrix_inv hn).christ (.pi fun i => hf.right (.basis i)) i j k

variable (h : Plate s u t) (hp : 0 < srad x)
  {a : P → KV 4 → Paint K} {b : Hy (Pr → V 4 → Paint ℝ)}
include h hp

theorem coframe (ha : Talk x t a b) (i : Fin 4) :
    Talk x t (fun p x => s.drum.coframe x (a p x) i)
      (fun p x => Recipe.coframe u.drum x (b p x) i) :=
  let v := (X (t:=t) hp).talk
  (v.right (.basis i)).add (((h.primer.talk.apply i).add (ha.apply i)).mv v)

theorem fabric (ha : Talk x t a b) :
    Talk x t (fun p => s.drum.fabric (a p)) (fun p => Recipe.fabric u.drum (b p)) :=
  let c := ha.coframe h hp
  let d i := (omegaFocus (t:=t) hp).talk.right (.basis i)
  mat fun i j => ((c i).dot (form.mv (c j))).add ((d i).mul (d j))

omit hp in
theorem cov (ha : Talk x t a b) {f : P → KV 4 → Sq 5 K} {g : Hy (Pr → V 4 → Sq 5 ℝ)}
    (hf : Talk x t f g) :
    Talk x t (fun p => s.drum.cov (a p) (f p)) (fun p => Recipe.cov u.drum (b p) (g p)) :=
  pi fun i => (hf.right (.basis i)).add (((h.primer.talk.apply i).add (ha.apply i)).comm hf)

variable (hr : (s.drum.blank x).det ≠ 0)
include hr

theorem backdrop (ha : Talk x t a b) (i j : Fin 4) :
    Talk x t (fun p x => s.drum.backdrop (a p) x i j)
      (fun p x => Recipe.backdrop u.drum (b p) x i j) :=
  (((ha.right (.basis i)).apply j).add ((h.primer.talk.apply i).comm (ha.apply j))).sub
    (.total fun k => ((h.blank hp).talk.gamma hr k i j).smul (ha.apply k))

theorem curvature (ha : Talk x t a b) (i j : Fin 4) :
    Talk x t (fun p x => s.drum.curvature (a p) x i j)
      (fun p x => Recipe.curvature u.drum (b p) x i j) :=
  let d := ha.backdrop h hp hr
  ((d i j).sub (d j i)).add ((ha.apply i).comm (ha.apply j))

theorem gauge (ha : Talk x t a b) (hn : (s.drum.fabric (a 0) x).det ≠ 0) :
    Talk x t (fun p => s.drum.gauge s.ink (a p))
      (fun p => Recipe.gauge u.drum u.ink (b p)) :=
  let g := (ha.fabric h hp).matrix_inv hn
  sub (.total fun i => .total fun j => (g.entry i j).smul (ha.backdrop h hp hr i j))
    (((zFocus hp).talk.pow 3).smul h.inkFocus.talk.sk)

theorem yang (ha : Talk x t a b) (hn : (s.drum.fabric (a 0) x).det ≠ 0) :
    Talk x t (fun p => s.drum.yang (a p)) (fun p => Recipe.yang u.drum (b p)) :=
  let g := ha.fabric h hp
  let r := g.gamma hn
  let f := ha.curvature h hp hr
  pi fun k => .total fun i => .total fun j => ((g.matrix_inv hn).entry i j).smul
    ((((ha.cov h (f j k)).apply i).sub
      (.total fun p => (r p i j).smul (f p k))).sub
      (.total fun p => (r p i k).smul (f j p)))

theorem ym (ha : Talk x t a b) (hn : (s.drum.fabric (a 0) x).det ≠ 0) :
    Talk x t (fun p => s.drum.wave s.ink (a p))
      (fun p => Recipe.wave u.drum u.ink (b p)) := by
  have z := ha.cov h (f := fun p => s.drum.gauge s.ink (a p))
    (g := fun p => Recipe.gauge u.drum u.ink (b p)) (ha.gauge h hp hr hn)
  have y := (ha.yang h hp hr hn).add z
  exact y

theorem initial {c : Charges K} {c' : Hy (Charges ℝ)} (hc : Reads c c')
    {f : KV 4 → Potential K} {g : Hy (V 4 → Potential ℝ)}
    (hf : Focus x (dt t) f g) :
    Talk x t (fun _ => s.drum.initial c f)
      (fun _ => Recipe.initial u.drum c' g) :=
  let a := ((h.blank hp).talk.matrix_inv hr).mm (hf.stress hp h hc).talk
  let r := coframe h hp (a := 0) (b := 0) Focus.zero
  pi fun i => (three.div two (by norm_num)).smul ((X hp).talk.wedge
    (.total fun j => (a.entry j i).smul (r j)))

end Focus

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Archive
